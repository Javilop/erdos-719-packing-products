import ProOneGate

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Products.Main
variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]
variable {F M C L X Y : Family α} {s D J Z R : Finset ι} {G : ι → Family α}
variable {U V T P Q A B E H O W U' H' T' : Finset α}
variable {r b l g m n : ι}
variable {i j k v z a x y w t h u f p q d c o j' i' x' y' : α}

omit [DecidableEq ι] in
theorem Witness.swap (a : Witness F M s G r U l i j x y H) :
    Witness F M s G r U l j i y x H := by
  refine ⟨⟨a.toNeed,a.active,a.pair,a.last,a.first,a.ne.symm,
    by rw [pair_comm];exact a.key,a.right,a.left,a.xy.symm,?_⟩,a.triple,
    by rw [erase_right_comm];exact a.footprint,a.yout,a.xout,a.gate.flip.pair⟩
  intro b h
  rw [union_comm] at h
  exact (a.values _ h).symm

omit [DecidableEq ι] in
theorem Witness.option (a : Witness F M s G r U l i j x y H)
    (u : w ∈ tips F s G r U i) : insert w H ∈ G l := by
  rcases a.values _ (mem_union_left _ u) with rfl|rfl
  · exact a.gate.left
  exact a.gate.flip.left

omit [DecidableEq ι] in
theorem Witness.spot (a : Witness F M s G r U l i j x y H)
    (u : w ∈ tips F s G r U i) (p : P ∈ G l) (v : w ∈ P) : P = insert w H := by
  rw [a.ends,mem_insert,mem_singleton] at p
  have n : w ∉ H := (a.values _ (mem_union_left _ u)).elim
    (fun h => h.symm ▸ a.xout) (fun h => h.symm ▸ a.yout)
  rcases p with rfl|rfl <;> rw [(mem_insert.mp v).resolve_right n]

omit [DecidableEq ι] in
theorem Witness.point (a : Witness F M s G r U l i j x y H)
    (u : w ∈ tips F s G r U i) : w ∈ pegs G l := by
  rw [a.gate.points,mem_insert,mem_singleton]
  exact a.values _ (mem_union_left _ u)

omit [DecidableEq ι] in
theorem Witness.rest (a : Witness F M s G r U l i j x y H)
    (_u : w ∈ tips F s G r U i) : swapOne U i w = insert w (insert j (tag G l U)) := by
  rw [swapOne,a.core,insert_erase (mem_erase.mpr ⟨a.ne.symm,a.last⟩)]

omit [DecidableEq ι] in
theorem Witness.points_away (a : Witness F M s G r U l i j x y H) :
    Disjoint (pegs G l) U := by
  rw [a.gate.points]
  apply disjoint_left.mpr
  intro t m
  rw [mem_insert,mem_singleton] at m
  rcases m with rfl|rfl
  · exact (mem_tips.mp a.left).1
  exact (mem_tips.mp a.right).1

omit [DecidableEq ι] in
theorem Witness.outside (a : Witness F M s G r U l i j x y H) : i ∉ H := by
  intro h
  have m : i ∈ H ∩ U := mem_inter.mpr ⟨h,a.first⟩
  rw [a.footprint] at m
  exact notMem_erase i U (mem_of_mem_erase m)

end Sauer.Products.Main
