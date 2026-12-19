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
    "Sauer.Products.Choices.product_all",
    "Sauer.Products.Choices.product_cover",
    "Sauer.Products.Choices.regions",
    "Sauer.Products.Choices.sparse_singles",
    "Sauer.Products.Choices.two_singles",
    "Sauer.Products.Choices.witness",
    "Sauer.Products.FirstTwo.base",
    "Sauer.Products.FirstTwo.direction",
    "Sauer.Products.FirstTwo.shared",
    "Sauer.Products.FirstTwo.size",
    "Sauer.Products.Local.at_single",
    "Sauer.Products.Local.both_excluded",
    "Sauer.Products.Main.Ask.at_pair",
    "Sauer.Products.Main.Ask.bilateral",
    "Sauer.Products.Main.Ask.compl",
    "Sauer.Products.Main.Ask.dispute",
    "Sauer.Products.Main.Ask.need",
    "Sauer.Products.Main.Ask.pegs_same",
    "Sauer.Products.Main.Ask.purchase",
    "Sauer.Products.Main.Ask.same",
    "Sauer.Products.Main.Ask.size",
    "Sauer.Products.Main.Ask.three",
    "Sauer.Products.Main.Ask.tips",
    "Sauer.Products.Main.Assisted.clean",
    "Sauer.Products.Main.Assisted.mono",
    "Sauer.Products.Main.Bags.above",
    "Sauer.Products.Main.Bags.billing",
    "Sauer.Products.Main.Bags.bound",
    "Sauer.Products.Main.Bags.codes_card",
    "Sauer.Products.Main.Bags.codes_shape",
    "Sauer.Products.Main.Bags.general",
    "Sauer.Products.Main.Bags.has",
    "Sauer.Products.Main.Bags.live",
    "Sauer.Products.Main.Bags.monochrome",
    "Sauer.Products.Main.Bags.one_per_pair",
    "Sauer.Products.Main.Bags.out",
    "Sauer.Products.Main.Bags.pays",
    "Sauer.Products.Main.Bags.three",
    "Sauer.Products.Main.Credit.exchange",
    "Sauer.Products.Main.Credit.mono",
    "Sauer.Products.Main.Crooked.center_in",
    "Sauer.Products.Main.Crooked.false",
    "Sauer.Products.Main.Crooked.flip",
    "Sauer.Products.Main.Crooked.next",
    "Sauer.Products.Main.Crooked.rare",
    "Sauer.Products.Main.Distinct.unique",
    "Sauer.Products.Main.Due.ask",
    "Sauer.Products.Main.Due.unique",
    "Sauer.Products.Main.Gate.core",
    "Sauer.Products.Main.Gate.diff",
    "Sauer.Products.Main.Gate.flip",
    "Sauer.Products.Main.Gate.left",
    "Sauer.Products.Main.Gate.number",
    "Sauer.Products.Main.Gate.pinned",
    "Sauer.Products.Main.Gate.points",
    "Sauer.Products.Main.Honour.mono",
    "Sauer.Products.Main.Need.another",
    "Sauer.Products.Main.Need.can",
    "Sauer.Products.Main.Need.choose",
    "Sauer.Products.Main.Need.clasp",
    "Sauer.Products.Main.Need.classify",
    "Sauer.Products.Main.Need.distinct",
    "Sauer.Products.Main.Need.either",
    "Sauer.Products.Main.Need.for_pair",
    "Sauer.Products.Main.Need.only_two_elsewhere",
    "Sauer.Products.Main.Need.saturated",
    "Sauer.Products.Main.Need.shape",
    "Sauer.Products.Main.Need.six",
    "Sauer.Products.Main.Need.small",
    "Sauer.Products.Main.Need.spread",
    "Sauer.Products.Main.Need.watch",
    "Sauer.Products.Main.Pending.force",
    "Sauer.Products.Main.Plan.claim",
    "Sauer.Products.Main.Plan.other",
    "Sauer.Products.Main.Scene.charge",
    "Sauer.Products.Main.Scene.charge_all",
    "Sauer.Products.Main.Scene.charge_pairs",
    "Sauer.Products.Main.Scene.charge_singles",
    "Sauer.Products.Main.Scene.forbid",
    "Sauer.Products.Main.Scene.four",
    "Sauer.Products.Main.Scene.purchase",
    "Sauer.Products.Main.Scene.regular",
    "Sauer.Products.Main.Scene.share",
    "Sauer.Products.Main.Scene.single_contact",
    "Sauer.Products.Main.Scene.unique_contact",
    "Sauer.Products.Main.Sole.atG",
    "Sauer.Products.Main.Sole.clean",
    "Sauer.Products.Main.Sole.coincide",
    "Sauer.Products.Main.Sole.finish",
    "Sauer.Products.Main.Sole.ident",
    "Sauer.Products.Main.Sole.missing",
    "Sauer.Products.Main.Sole.sizeU",
    "Sauer.Products.Main.WholePair.charge",
    "Sauer.Products.Main.Witness.across",
    "Sauer.Products.Main.Witness.agree",
    "Sauer.Products.Main.Witness.aligned",
    "Sauer.Products.Main.Witness.all_pegs",
    "Sauer.Products.Main.Witness.cannot",
    "Sauer.Products.Main.Witness.core",
    "Sauer.Products.Main.Witness.dispute",
    "Sauer.Products.Main.Witness.distinguish",
    "Sauer.Products.Main.Witness.equal_direction",
    "Sauer.Products.Main.Witness.free_end",
    "Sauer.Products.Main.Witness.gate",
    "Sauer.Products.Main.Witness.next_tag",
    "Sauer.Products.Main.Witness.not_mixed",
    "Sauer.Products.Main.Witness.one_touch",
    "Sauer.Products.Main.Witness.option",
    "Sauer.Products.Main.Witness.outside",
    "Sauer.Products.Main.Witness.point",
    "Sauer.Products.Main.Witness.points_away",
    "Sauer.Products.Main.Witness.redeem",
    "Sauer.Products.Main.Witness.rest",
    "Sauer.Products.Main.Witness.shared",
    "Sauer.Products.Main.Witness.spot",
    "Sauer.Products.Main.Witness.swap",
    "Sauer.Products.Main.Witness.tag_two",
    "Sauer.Products.Main.Witness.through",
    "Sauer.Products.Main.Witness.tip_neq",
    "Sauer.Products.Main.Witness.transverse",
    "Sauer.Products.Main.at_most_six",
    "Sauer.Products.Main.both",
    "Sauer.Products.Main.capacity",
    "Sauer.Products.Main.cheap_colour",
    "Sauer.Products.Main.cheap_paint",
    "Sauer.Products.Main.choices_D",
    "Sauer.Products.Main.collect",
    "Sauer.Products.Main.double_bound",
    "Sauer.Products.Main.enough",
    "Sauer.Products.Main.few_singles",
    "Sauer.Products.Main.mem_requests",
    "Sauer.Products.Main.mem_same",
    "Sauer.Products.Main.monochromatic_pair",
    "Sauer.Products.Main.packing_size",
    "Sauer.Products.Main.paint.old",
    "Sauer.Products.Main.paint.unique",
    "Sauer.Products.Main.pegs_away",
    "Sauer.Products.Main.planning",
    "Sauer.Products.Main.same_pair",
    "Sauer.Products.Main.select",
    "Sauer.Products.Main.separate_groups",
    "Sauer.Products.Main.triple",
    "Sauer.Products.Order.no_single",
    "Sauer.Products.Paid.extend",
    "Sauer.Products.Paid.mono",
    "Sauer.Products.ProductLinks.enough",
    "Sauer.Products.Regions.cost",
    "Sauer.Products.Regions.hit",
    "Sauer.Products.Regions.pay",
    "Sauer.Products.apex_required",
    "Sauer.Products.blockKeys_size",
    "Sauer.Products.card_complement_pair",
    "Sauer.Products.common_count",
    "Sauer.Products.det_ends",
    "Sauer.Products.either_piece",
    "Sauer.Products.ends_payment",
    "Sauer.Products.erdos_719_by_products",
    "Sauer.Products.erdos_719_product_links",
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
    "Sauer.Products.products_literal",
    "Sauer.Products.recover_ends",
    "Sauer.Products.shared_pair",
    "Sauer.Products.side_tip",
    "Sauer.Products.single_piece",
    "Sauer.Products.swap_avoid",
    "Sauer.Products.swap_form",
    "Sauer.Products.swap_hit",
    "Sauer.Products.swap_size",
    "Sauer.Products.three_contacts",
    "Sauer.Products.together",
    "Sauer.Products.union_uniform",
    "Sauer.Products.upgrade",
    "Sauer.Products.whole_iff",
    "Sauer.Products.witness_pay",
    "Sauer.Products.witness_unique",
    "Sauer.Small.Apart.combine",
    "Sauer.Small.Apart.disjoint",
    "Sauer.Small.Apart.mono",
    "Sauer.Small.FourBound.components",
    "Sauer.Small.Local.base",
    "Sauer.Small.Local.down",
    "Sauer.Small.Local.of_small",
    "Sauer.Small.Local.restrict",
    "Sauer.Small.Paid.combine",
    "Sauer.Small.at_link",
    "Sauer.Small.at_link_size",
    "Sauer.Small.at_residue",
    "Sauer.Small.cone_apart",
    "Sauer.Small.cone_cover",
    "Sauer.Small.cone_pack",
    "Sauer.Small.cone_size",
    "Sauer.Small.pack_glue",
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
    source = (formal / "ProOneBridge.lean").read_text()
    require(statement(source, "erdos_719_by_products") ==
            head + "ByProducts (simplices H 3) →" + three, "Mixed product statement")
    source = (formal / "ProOneLinks.lean").read_text()
    require(statement(source, "erdos_719_product_links") ==
            prefix + " ProductLinks r (simplices H r) →" + body, "Product links statement")
    print(f"Five definitions and three restricted #719 conclusions match Formal Conjectures at {rev}.")
    print("Extra hypotheses: ByPieces or ByProducts at rank 3, ProductLinks for the link reduction.")

def audit(log):
    actual = set()
    for line in log.read_text().splitlines():
        m = re.fullmatch(r"'([^']+)' (depends on axioms: \[(.*?)\]|does not depend on any axioms)", line)
        if not m:
            require(not line.strip(), "Unparsed axiom report: " + line)
            continue
        require(m[1] not in actual, "Duplicate axiom report for " + m[1])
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
