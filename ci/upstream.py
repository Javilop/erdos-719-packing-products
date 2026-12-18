"""Upstream comparison and verification of axiom reports for the main results."""
import argparse
import hashlib
from pathlib import Path
import re
import subprocess as sp

root = Path(__file__).resolve().parents[1]
formal = root / "formal"
rev = "7f9b65c76dcfa68df420cf2418345bcdad40c19d"
upstream = {
    "FormalConjecturesForMathlib/Combinatorics/Hypergraph/Finite.lean":
    "0823fba654c8fd849c821338e6624aefac6935a92836523dde9eb6524874949a",
    "FormalConjectures/ErdosProblems/719.lean":
    "7aa1bb617ff3de9f3a68e6f2e91e5055acd2eecced677628f341a342130f18d5",
}
reports = {
    "Sauer.MaximalSize.hit",
    "Sauer.Packed.add",
    "Sauer.Pays.mono",
    "Sauer.Private.clear",
    "Sauer.Private.eq",
    "Sauer.Private.meet",
    "Sauer.Private.share",
    "Sauer.Private.unique",
    "Sauer.Products.Apart.disjoint",
    "Sauer.Products.Apart.packed",
    "Sauer.Products.Apart.symm",
    "Sauer.Products.Choices.allPairs",
    "Sauer.Products.Choices.atMostTwo",
    "Sauer.Products.Choices.complete",
    "Sauer.Products.Choices.helpers",
    "Sauer.Products.Choices.hit",
    "Sauer.Products.Choices.list_bound",
    "Sauer.Products.Choices.more",
    "Sauer.Products.Choices.one_position",
    "Sauer.Products.Choices.one_single",
    "Sauer.Products.Choices.pivot_size",
    "Sauer.Products.Choices.prescription",
    "Sauer.Products.Choices.regions",
    "Sauer.Products.Choices.two_singles",
    "Sauer.Products.Choices.witness",
    "Sauer.Products.FirstTwo.base",
    "Sauer.Products.FirstTwo.direction",
    "Sauer.Products.FirstTwo.shared",
    "Sauer.Products.FirstTwo.size",
    "Sauer.Products.Local.at_single",
    "Sauer.Products.Local.both_excluded",
    "Sauer.Products.Order.no_single",
    "Sauer.Products.Paid.extend",
    "Sauer.Products.Paid.mono",
    "Sauer.Products.Regions.cost",
    "Sauer.Products.Regions.hit",
    "Sauer.Products.Regions.pay",
    "Sauer.Products.apex_required",
    "Sauer.Products.blockKeys_size",
    "Sauer.Products.card_complement_pair",
    "Sauer.Products.common_count",
    "Sauer.Products.det_ends",
    "Sauer.Products.ends_payment",
    "Sauer.Products.erdos_719_products",
    "Sauer.Products.finish_order",
    "Sauer.Products.forms",
    "Sauer.Products.free_pair",
    "Sauer.Products.good_pivot",
    "Sauer.Products.joined",
    "Sauer.Products.key_of_pair",
    "Sauer.Products.key_of_witness",
    "Sauer.Products.key_symm",
    "Sauer.Products.many_rows",
    "Sauer.Products.mem_blockKeys",
    "Sauer.Products.mem_tips",
    "Sauer.Products.omit_in",
    "Sauer.Products.other_faces",
    "Sauer.Products.paired_payment",
    "Sauer.Products.pay_same_tip",
    "Sauer.Products.prescribe",
    "Sauer.Products.prescribe_b",
    "Sauer.Products.recover_ends",
    "Sauer.Products.shared_pair",
    "Sauer.Products.side_tip",
    "Sauer.Products.single_piece",
    "Sauer.Products.swap_avoid",
    "Sauer.Products.swap_form",
    "Sauer.Products.swap_hit",
    "Sauer.Products.swap_size",
    "Sauer.Products.three_contacts",
    "Sauer.Products.union_uniform",
    "Sauer.Products.whole_iff",
    "Sauer.Products.witness_pay",
    "Sauer.Products.witness_unique",
    "Sauer.Touch.common",
    "Sauer.Touch.keep",
    "Sauer.Touch.side",
    "Sauer.Touch.symm",
    "Sauer.Touch.unique",
    "Sauer.after_cover",
    "Sauer.erdos_719_of_cover",
    "Sauer.in_contact",
    "Sauer.long_contact",
    "Sauer.mark_sub",
    "Sauer.marked",
    "Sauer.mem_overlap",
    "Sauer.pack_exists",
    "Sauer.partition_of_packing",
    "Sauer.self_touch",
    "Sauer.simplex",
    "Sauer.touching_face",
    "Sauer.vanish",
}


def require(cond, msg):
    if not cond:
        raise ValueError(msg)


def extract(text, pat):
    m = re.search(pat, text, re.S)
    require(m, "Pattern missing: " + pat)
    return m[1]


def compare(directory):
    data = {}
    for path, digest in upstream.items():
        name = path.split("/")[-1]
        if directory is not None:
            raw = (directory/name).read_bytes()
        else:
            url = f"https://raw.githubusercontent.com/google-deepmind/formal-conjectures/{rev}/{path}"
            raw = sp.check_output(["curl", "-fsSL", "--retry", "4", "--max-time", "75", url])
        require(hashlib.sha256(raw).hexdigest() == digest, f"Unexpected upstream {name}")
        data[name] = raw.decode()
    local = (formal/"Statement.lean").read_text()
    for name in ("IsUniform", "ContainsCompleteHypergraph", "IsCompleteHypergraphDecomposition",
                 "extremalNumber", "cliqueExtremalNumber"):
        pattern = r"(?m)^((?:noncomputable )?def " + name + r" .*?)\n\n"
        require(extract(local, pattern) == extract(data["Finite.lean"], pattern), name)
    def statement(text, name):
        return " ".join(extract(text, r"theorem "+name+r" :(.*?) := by").split())
    stmt = statement(data["719.lean"], "erdos_719")
    prefix = "∀ r : ℕ, 2 ≤ r → ∀ (n : ℕ) (H : Finset (Finset (Fin n))),"
    require(stmt.startswith(prefix), "Unexpected upstream quantifiers")
    body = stmt[len(prefix):]

    source = (formal / "ProductBridge.lean").read_text()
    three = re.sub(r"\br\b", "3", body)
    head = "∀ (n : ℕ) (H : Finset (Finset (Fin n))), "
    require(statement(source, "erdos_719_products") ==
            head + "ByPieces (simplices H 3) →" + three, "Rank-three product statement")
    print(f"Five definitions and the restricted #719 conclusion match Formal Conjectures at {rev}.")
    print("Rank 3 with ByPieces (simplices H 3). The packing condition is defined in ProductBridge and ProductChoices.")

def audit(log):
    actual = set()
    for line in log.read_text().splitlines():
        m = re.fullmatch(r"'([^']+)' (depends on axioms: \[(.*?)\]|does not depend on any axioms)", line)
        if not m:
            require(not line.strip(), "Unparsed axiom report: " + line)
            continue
        actual.add(m[1])
        used = set(m[3].split(", ")) if m[3] else set()
        require(used <= {"propext", "Classical.choice", "Quot.sound"}, line)
    require(actual == reports, f"Unexpected or missing reports {actual ^ reports}")
    print(f"{len(actual)} reports checked. Only standard axioms.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--upstream", action="store_true")
    parser.add_argument("--source-dir", type=Path)
    parser.add_argument("--axioms", type=Path)
    args = parser.parse_args()
    if args.upstream or args.source_dir:
        compare(args.source_dir)
    if args.axioms:
        audit(args.axioms)
    if not any((args.upstream, args.source_dir, args.axioms)):
        parser.error("Choose --upstream, --source-dir or --axioms.")
