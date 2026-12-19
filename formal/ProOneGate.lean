import ProOneFourth

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Products.Main
variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]
variable {F M C L X Y : Family α} {s D J Z R : Finset ι} {G : ι → Family α}
variable {U V T P Q A B E H O W U' H' T' : Finset α}
variable {r b l g m n : ι}
variable {i j k v z a x y w t h u f p q d c o j' i' x' y' : α}

structure Gate (G : ι → Family α) (l : ι) (H : Finset α) (x y : α) : Prop where
  size : H.card = 3
  xout : x ∉ H
  yout : y ∉ H
  xy : x ≠ y
  pair : G l = {insert x H,insert y H}

def plate (G : ι → Family α) (l : ι) : Finset α :=
  ((G l).biUnion id).filter (fun a => ∀ P ∈ G l, a ∈ P)

def pegs (G : ι → Family α) (l : ι) : Finset α :=
  ((G l).biUnion id) \ plate G l

def tag (G : ι → Family α) (l : ι) (U : Finset α) : Finset α := plate G l ∩ U

omit [DecidableEq ι] in
theorem Witness.gate (a : Witness F M s G r U l i j x y H) : Gate G l H x y :=
  ⟨a.triple,a.xout,a.yout,a.xy,a.ends⟩

omit [DecidableEq ι] in
theorem Gate.flip (a : Gate G l H x y) : Gate G l H y x :=
  ⟨a.size,a.yout,a.xout,a.xy.symm,by rw [pair_comm];exact a.pair⟩

omit [DecidableEq ι] in
theorem Gate.left (a : Gate G l H x y) : insert x H ∈ G l := by
  rw [a.pair];exact mem_insert_self _ _

omit [DecidableEq ι] in
theorem Gate.diff (a : Gate G l H x y) : insert x H ≠ insert y H := by
  intro t
  have v : x ∈ insert y H := t ▸ mem_insert_self _ _
  exact a.xy ((mem_insert.mp v).resolve_right a.xout)

omit [DecidableEq ι] in
theorem Gate.core (a : Gate G l H x y) : plate G l = H := by
  ext i
  constructor
  · intro j
    have t := (mem_filter.mp j).2
    exact (mem_insert.mp (t _ a.left)).resolve_left fun f =>
      a.xy (f.symm.trans ((mem_insert.mp (t _ a.flip.left)).resolve_right
        (fun c => a.xout (f ▸ c))))
  intro j
  refine mem_filter.mpr ⟨mem_biUnion.mpr ⟨_,a.left,mem_insert_of_mem j⟩,?_⟩
  intro P p
  rw [a.pair,mem_insert,mem_singleton] at p
  rcases p with rfl|rfl <;> exact mem_insert_of_mem j

omit [DecidableEq ι] in
theorem Gate.points (a : Gate G l H x y) : pegs G l = {x,y} := by
  rw [pegs,a.core,a.pair]
  ext i
  simp only [mem_sdiff,mem_biUnion,mem_insert,mem_singleton,id_eq]
  have := a.xout
  have := a.yout
  grind

omit [DecidableEq ι] in
theorem Gate.number (a : Gate G l H x y) : (G l).card = 2 := by rw [a.pair,card_pair a.diff]

omit [DecidableEq ι] in
theorem Witness.core (a : Witness F M s G r U l i j x y H) :
    tag G l U = (U.erase i).erase j := by rw [tag,a.gate.core,a.footprint]

omit [DecidableEq ι] in
theorem Witness.tag_two (a : Witness F M s G r U l i j x y H) : (tag G l U).card = 2 := by
  rw [a.core];exact card_complement_pair a.sizeU a.first a.last a.ne

end Sauer.Products.Main
