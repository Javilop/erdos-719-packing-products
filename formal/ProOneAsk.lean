import ProOneSat

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Products.Main
variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]
variable {F M C L X Y : Family α} {s D J Z R : Finset ι} {G : ι → Family α}
variable {U V T P Q A B E H O W U' H' T' : Finset α}
variable {r b l g m n : ι}
variable {i j k v z a x y w t h u f p q d c o j' i' x' y' : α}

def row (G : ι → Family α) (r : ι) : Finset α := (G r).biUnion id

def Ask (F M : Family α) (s : Finset ι) (G : ι → Family α) (r l : ι) : Prop :=
  ∃ i j x y H, Witness F M s G r (row G r) l i j x y H

def label (G : ι → Family α) (l r : ι) : Finset α := tag G l (row G r)

def SoloD (F : Family α) (s : Finset ι) (G : ι → Family α) (r : ι) : Prop :=
  Distinct F s G r (row G r)

def Pending (F M : Family α) (s : Finset ι) (G : ι → Family α) (r : ι) : Prop :=
  Need F M s G r (row G r) ∧ ∀ l, Ask F M s G r l →
    ∃ b, Ask F M s G b l ∧ label G l r ≠ label G l b

def requests (F M : Family α) (s : Finset ι) (G : ι → Family α) (r : ι) : Finset ι := by
  classical
  exact s.filter (Ask F M s G r)

omit [DecidableEq ι] in
theorem Sole.ident (a : Sole F M s G r U) : row G r = U := by simp [row,a.single]

omit [DecidableEq ι] in
theorem Ask.need (d : Ask F M s G r l) : Need F M s G r (row G r) := by
  obtain ⟨_,_,_,_,_,a⟩ := d
  exact a.toNeed

omit [DecidableEq ι] in
theorem Ask.at_pair (d : Ask F M s G r l) : l ∈ s ∧ (G l).card = 2 := by
  obtain ⟨_,_,_,_,_,a⟩ := d
  exact ⟨a.active,a.pair⟩

omit [DecidableEq ι] in
theorem mem_requests : l ∈ requests F M s G r ↔ Ask F M s G r l := by
  classical
  exact ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨h.at_pair.1,h⟩⟩

omit [DecidableEq ι] in
theorem Ask.size (d : Ask F M s G r l) : (label G l r).card = 2 := by
  obtain ⟨_,_,_,_,_,a⟩ := d
  exact a.tag_two

omit [DecidableEq ι] in
theorem Ask.three (d : Ask F M s G r l) : (plate G l).card = 3 := by
  obtain ⟨_,_,_,_,_,a⟩ := d
  rw [a.gate.core,a.triple]

omit [DecidableEq ι] in
theorem Ask.tips (d : Ask F M s G r l) : (pegs G l).card = 2 := by
  obtain ⟨_,_,_,_,_,a⟩ := d
  rw [a.gate.points,card_pair a.xy]

omit [DecidableEq ι] in
theorem Ask.compl (d : Ask F M s G r l) : (row G r \ plate G l).card = 2 := by
  have t := d.size
  rw [label,tag,inter_comm] at t
  have h := card_sdiff_add_card_inter (row G r) (plate G l)
  rw [d.need.sizeU,t] at h
  omega

theorem Ask.pegs_same (d : Ask F M s G r l) (d' : Ask F M s G r g)
    (n : ¬ SoloD F s G r) : pegs G l = pegs G g := by
  obtain a|⟨w,t,a⟩ := d.need.classify
  · exact (n a).elim
  obtain ⟨_,_,_,_,_,v⟩ := d
  obtain ⟨_,_,_,_,_,u⟩ := d'
  rw [v.all_pegs a,u.all_pegs a]

end Sauer.Products.Main
