import ProOneBills

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Products.Main
variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]
variable {F M C L X Y : Family α} {s D J Z R : Finset ι} {G : ι → Family α}
variable {U V T P Q A B E H O W U' H' T' : Finset α}
variable {r b l g m n : ι}
variable {i j k v z a x y w t h u f p q d c o j' i' x' y' : α}

def Clean (F : Family α) (s : Finset ι) (G : ι → Family α) (r : ι)
    (U : Finset α) (C : Family α) : Prop :=
  ∃ X : Family α, Uniform 3 X ∧ X.card ≤ 3 ∧
    ∀ T ∈ F, Local s G r T → Touch U T → Paid (C ∪ X) T

omit [DecidableEq ι] in
theorem Sole.finish (a : Sole F M s G r U) (hi : i ∈ U) (hj : j ∈ U)
    (ne : i ≠ j) (z : A.card = 3)
    (left : ∀ w ∈ tips F s G r U i, Paid (insert A C) (swapOne U i w))
    (right : ∀ w ∈ tips F s G r U j, Paid (insert A C) (swapOne U j w)) :
    Clean F s G r U C := by
  have u := a.sizeU
  obtain ⟨ft,c⟩ := FirstTwo.size u hi hj ne
  let L := insert A (FirstTwo U i j)
  have f : FirstTwo U i j ⊆ C ∪ L :=
    fun _ h => mem_union_right _ (mem_insert_of_mem h)
  have g : insert A C ⊆ C ∪ L :=
    insert_subset (mem_union_right _ (mem_insert_self ..)) subset_union_left
  refine ⟨L,?_,(card_insert_le _ _).trans (by omega),?_⟩
  · intro R h
    rcases mem_insert.mp h with rfl|e
    · exact z
    exact ft R e
  intro T t lt hit
  by_cases q : U = T
  · rw [← q]
    exact (FirstTwo.base u hi hj ne).mono f
  obtain ⟨b,hb,w,wo,rfl⟩ := swap_form u (a.size4 _ t) hit q
  by_cases bi : b = i
  · subst b
    exact (left w (mem_tips.mpr ⟨wo,t,lt⟩)).mono g
  by_cases bj : b = j
  · subst b
    exact (right w (mem_tips.mpr ⟨wo,t,lt⟩)).mono g
  exact ((FirstTwo.direction u hi hj ne bi bj).extend (subset_insert w _)).mono f

omit [DecidableEq ι] in
theorem Sole.missing (a : Sole F M s G r U) (hi : i ∈ U)
    (abs : ¬ (tips F s G r U i).Nonempty) : Clean F s G r U C := by
  obtain ⟨j,t⟩ := card_pos.mp (show 0 < (U.erase i).card by rw [card_erase_of_mem hi,a.sizeU];decide)
  obtain ⟨ne,hj⟩ := mem_erase.mp t
  refine a.finish hi hj ne.symm (A := U.erase j)
    (by rw [card_erase_of_mem hj,a.sizeU]) (fun w h => (abs ⟨w,h⟩).elim) ?_
  exact fun w _ => ⟨_,mem_insert_self ..,subset_insert w _⟩

omit [DecidableEq ι] in
theorem Sole.coincide (a : Sole F M s G r U) (hi : i ∈ U) (hj : j ∈ U)
    (ne : i ≠ j) (l : tips F s G r U i = {w}) (k : tips F s G r U j = {w}) :
    Clean F s G r U C := by
  have out := (mem_tips.mp (show w ∈ tips F s G r U i by rw [l];simp)).1
  let A := insert w ((U.erase i).erase j)
  have z : A.card = 3 := by
    have q : w ∉ (U.erase i).erase j :=
      fun h => out (mem_of_mem_erase (mem_of_mem_erase h))
    unfold A
    rw [card_insert_of_notMem q,card_complement_pair a.sizeU hi hj ne]
  have h := pay_same_tip (insert A C)
    (show insert w ((U.erase i).erase j) ∈ insert A C from mem_insert_self ..)
  apply a.finish hi hj ne z
  · rw [l]
    simpa using h.1
  rw [k]
  simpa using h.2

end Sauer.Products.Main
