import ProductHelpers

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Products
variable {α : Type*} [DecidableEq α]
variable {F M X Y C : Family α} {U V T P Q : Finset α}

variable {i j w b : α}

lemma card_complement_pair (u : U.card = 4) (hi : i ∈ U) (hj : j ∈ U) (ne : i ≠ j) :
    ((U.erase i).erase j).card = 2 := by
  rw [card_erase_of_mem (mem_erase.mpr ⟨ne.symm,hj⟩),card_erase_of_mem hi,u]

lemma FirstTwo.size (u : U.card = 4) (hi : i ∈ U) (hj : j ∈ U) (ne : i ≠ j) :
    Uniform 3 (FirstTwo U i j) ∧ (FirstTwo U i j).card ≤ 2 := by
  refine ⟨?_, card_image_le.trans (card_complement_pair u hi hj ne).le⟩
  intro T t
  obtain ⟨a,ha,rfl⟩ := mem_image.mp t
  simp [(mem_erase.mp ha).1, (mem_erase.mp (mem_erase.mp ha).2).1, ne.symm]

lemma FirstTwo.base (u : U.card = 4) (hi : i ∈ U) (hj : j ∈ U) (ne : i ≠ j) :
    Paid (FirstTwo U i j) U := by
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < ((U.erase i).erase j).card by
    rw [card_complement_pair u hi hj ne];decide)
  exact ⟨_,mem_image.mpr ⟨a,ha,rfl⟩,insert_subset (mem_of_mem_erase (mem_of_mem_erase ha))
    (insert_subset hj (singleton_subset_iff.mpr hi))⟩

lemma FirstTwo.direction (u : U.card = 4) (hi : i ∈ U) (hj : j ∈ U) (ne : i ≠ j)
    (bi : b ≠ i) (bj : b ≠ j) : Paid (FirstTwo U i j) (U.erase b) := by
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (((U.erase i).erase j).erase b).card by
    by_cases m : b ∈ (U.erase i).erase j
    · rw [card_erase_of_mem m,card_complement_pair u hi hj ne];decide
    · rw [erase_eq_of_notMem m,card_complement_pair u hi hj ne];decide)
  obtain ⟨ab,h⟩ := mem_erase.mp ha
  exact ⟨_,mem_image.mpr ⟨a,h,rfl⟩,insert_subset
    (mem_erase.mpr ⟨ab,mem_of_mem_erase (mem_of_mem_erase h)⟩)
    (insert_subset (mem_erase.mpr ⟨bj.symm,hj⟩)
      (singleton_subset_iff.mpr (mem_erase.mpr ⟨bi.symm,hi⟩)))⟩

lemma FirstTwo.shared (u : U.card = 4) (v : V.card = 4)
    (hi : i ∈ U) (hj : j ∈ U) (ne : i ≠ j)
    (incl : U ∩ V ⊆ ({i,j} : Finset α))
    (a : Touch U T) (b : Touch V T) (t : T.card = 4) :
    Paid (FirstTwo U i j) T := by
  by_cases e : U = T
  · rw [← e]
    exact FirstTwo.base u hi hj ne
  obtain ⟨z,hz,nz⟩ := vanish (u.trans t.symm) e
  have item : z ∉ ({i,j} : Finset α) := by
    intro m
    obtain ⟨w,hw,hv⟩ := b.common (k := 3) v
    have sub : (U.erase z) ∩ w ⊆ ({i,j} : Finset α).erase z := by
      intro x hx
      obtain ⟨p,q⟩ := mem_inter.mp hx
      exact mem_erase.mpr ⟨(mem_erase.mp p).1,
        incl (mem_inter.mpr ⟨mem_of_mem_erase p,hv.1 q⟩)⟩
    have h := (card_le_card sub)
    rw [card_erase_of_mem m,show ({i,j} : Finset α).card = 2 by simp [ne]] at h
    have g := card_le_card (union_subset (a.side hz nz) hv.2)
    have f := card_union_add_card_inter (U.erase z) w
    rw [card_erase_of_mem hz] at f
    omega
  exact (FirstTwo.direction u hi hj ne
    (fun e => item (by simp [e])) (fun e => item (by simp [e]))).extend (a.side hz nz)

lemma pay_same_tip (X : Family α) (tip : insert w ((U.erase i).erase j) ∈ X) :
    Paid X (swapOne U i w) ∧ Paid X (swapOne U j w) :=
  ⟨⟨_,tip,insert_subset_insert w (erase_subset ..)⟩,⟨_,tip,insert_subset_insert w
      (by rw [erase_right_comm];exact erase_subset ..)⟩⟩

end Sauer.Products
