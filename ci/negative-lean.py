"""Recheck the theorem signatures, then require a proof failure in each
altered declaration. These are sensitivity tests, not disproofs of the edits."""
from pathlib import Path
import re
import subprocess as sp
from tempfile import TemporaryDirectory

formal = Path(__file__).resolve().parents[1] / "formal"
header = """import ProOneStatement
import ProOneSpreadOut

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Products
variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]
open Main
variable {β : Type*} [DecidableEq β] {l b : ι} {D : Finset ι}
variable {F M : Family α} {U : Finset α} {s : Finset ι}
variable {G : ι → Family α} {r : ι} {i j : α}
"""
cases = [
    ("group capacity", "ProductTwo", "Choices.atMostTwo", "(G l).card ≤ 2", "(G l).card ≤ 3"),
    ("number of singles", "ProductTwo", "Choices.atMostTwo", "1).card ≤ 2", "1).card ≤ 3"),
    ("multiplicative bound", "ProductTwo", "Choices.atMostTwo", "3 * M.card", "2 * M.card"),
    ("triple size", "ProductTwo", "Choices.atMostTwo", "Uniform 3 L", "Uniform 2 L"),
    ("prescribed directions", "ProductOrder", "Choices.prescription", "ne : i ≠ j", "ne : i = j"),
    ("cost of one piece", "ProductBridge", "single_piece", "C.card ≤", "C.card <"),
    ("cost of joined pieces", "ProductBridge", "joined", "3 * M.card", "2 * M.card"),
    ("strict extremal inequality", "ProductBridge", "erdos_719_products", "D.card ≤", "D.card <"),
    ("wrong rank", "ProductBridge", "erdos_719_products", "H.IsUniform 3", "H.IsUniform 4"),
    ("omit the product input", "ProductBridge", "erdos_719_products", "ByPieces (simplices H 3)", "True"),
    ("six different witnesses", "ProOneSix", "Need.six", "6 ≤", "7 ≤"),
    ("D incidence bound", "ProOneBound", "at_most_six", "D.card ≤ 6", "D.card ≤ 5"),
    ("threshold for a shared core", "ProOneCompare", "Ask.same", "i ∈ row G b \\ plate G l", "i ∈ row G b"),
    ("number of monochromatic pairs", "ProOneColour", "cheap_colour", "3 * (sameColour E edge f).card", "4 * (sameColour E edge f).card"),
    ("Theorem 1 group size", "ProOneTheorem", "Choices.product_cover", "(G l).card ≤ 2", "(G l).card ≤ 3"),
    ("Theorem 1 covering cost", "ProOneTheorem", "Choices.product_cover", "3 * M.card", "2 * M.card"),
    ("Theorem 1 triple size", "ProOneTheorem", "Choices.product_cover", "Uniform 3 C", "Uniform 2 C"),
    ("Theorem 1 full-cover test", "ProOneTheorem", "Choices.product_all", "¬ AtMostOneSingle s G T", "AtMostOneSingle s G T"),
    ("sparse-single threshold", "ProOneSpreadOut", "Choices.sparse_singles", "(U ∩ V).card ≤ 1", "(U ∩ V).card ≤ 2"),
    ("literal nonempty groups", "ProOneStatement", "products_literal", "1 ≤ (G i).card", "0 ≤ (G i).card"),
    ("literal separation", "ProOneStatement", "products_literal", "(P ∩ Q).card ≤ 2", "(P ∩ Q).card ≤ 3"),
    ("literal global maximum", "ProOneStatement", "products_literal", "L.card ≤ s.card", "L.card ≤ s.card + 1"),
    ("literal paired contacts", "ProOneStatement", "products_literal", "G i, 3 ≤ (T ∩ P).card) ∨", "G i, 2 ≤ (T ∩ P).card) ∨"),
    ("literal singleton contacts", "ProOneStatement", "products_literal", ")).card ≤ 1) →", ")).card ≤ 2) →"),
    ("mixed rank-three decomposition", "ProOneBridge", "erdos_719_by_products", "D.card ≤", "D.card <"),
    ("higher-rank link decomposition", "ProOneLinks", "erdos_719_product_links", "D.card ≤", "D.card <"),
]


def run(path, change):
    text = header
    regions = []
    for i, (label, module, name, old, new) in enumerate(cases):
        source = (formal / (module + ".lean")).read_text()
        block = source.split("theorem " + name + " ", 1)[1].split("\n\n", 1)[0]
        if block.count(old) != 1:
            raise ValueError(f"{label} changed upstream")
        body = block.replace(old, new) if change else block
        text += f"\ntheorem control_{i} " + body + "\n"
        last = text.count("\n")
        start = last - body.split(":= by\n", 1)[1].count("\n") - 1
        anchor = text.splitlines()[start - 1].rindex("by")
        regions.append((label, (start, anchor), (last + 1, 0)))
    path.write_text(text + "\nend Sauer.Products\n")
    cmd = ["lake", "env", "lean", "-j1", "-M4096", str(path.relative_to(formal))]
    result = sp.run(cmd, cwd=formal, text=True, capture_output=True)
    log = result.stdout + result.stderr
    if not change:
        if result.returncode:
            raise RuntimeError(log)
        print(f"Accepted {len(regions)} unchanged copies.", flush=True)
        return
    if result.returncode != 1 or any(term in log.lower() for term in
            ["unknown module", "unknown identifier", "unexpected token", "unexpected end",
             "invalid field", "maximum recursion", "maximum number of heartbeats", "out of memory"]):
        raise RuntimeError(log)
    errors = [(int(x), int(y)) for x, y in re.findall(r"Negative.lean:(\d+):(\d+): error", log)]
    for label, first, last in regions:
        if not any(first <= x < last for x in errors):
            raise RuntimeError(f"No proof error for {label}.\n{log}")
        print(f"Rejected edit to {label} as expected.", flush=True)
    if any(not any(first <= x < last for _, first, last in regions) for x in errors):
        raise RuntimeError(log)


with TemporaryDirectory(dir=formal) as folder:
    file = Path(folder) / "Negative.lean"
    run(file, False)
    run(file, True)
