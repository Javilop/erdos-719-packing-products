import ProductInitial

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Products
variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]
variable {F M X Y C : Family α} {U V T P Q : Finset α} {s : Finset ι}

variable {G : ι → Family α} {r : ι} {i j w t : α}

structure Order (F : Family α) (s : Finset ι) (G : ι → Family α)
    (r : ι) (U : Finset α) (i j : α) (D : Finset ι) (L : Family α) : Prop where
  inside : D ⊆ s
  small : D.card ≤ 3
  helpers : ∀ l ∈ D, (G l).card = 2 ∧ ({i,j} : Finset α) ∈ blockKeys U (G l)
  uniform : Uniform 3 L
  cost : L.card ≤ 3 * (D.card + 1)
  initial : FirstTwo U i j ⊆ L
  pairs : ∀ l ∈ D, ∀ T, (∀ Z ∈ G l, Touch T Z) → Paid L T
  locals : ∀ T ∈ F, Local s G r T → Touch U T → Paid L T

omit [DecidableEq ι] in
/-- After covering both lists by a combination of helper fees and the
last face, all local contacts are covered. -/
theorem finish_order (sz : Uniform 4 F) (u : U.card = 4)
    (hi : i ∈ U) (hj : j ∈ U) (ne : i ≠ j)
    (D : Finset ι) (inside : D ⊆ s) (small : D.card ≤ 3)
    (used : ∀ l ∈ D, (G l).card = 2 ∧ ({i,j} : Finset α) ∈ blockKeys U (G l))
    (L : Family α) (uc : Uniform 3 L) (cc : L.card ≤ 3 * D.card)
    (groups : ∀ l ∈ D, ∀ T, (∀ Z ∈ G l, Touch T Z) → Paid (FirstTwo U i j ∪ L) T)
    (Z : Finset α) (z : Z.card = 3)
    (left : ∀ w ∈ tips F s G r U i, Paid (insert Z L) (swapOne U i w))
    (right : ∀ w ∈ tips F s G r U j, Paid (insert Z L) (swapOne U j w)) :
    Order F s G r U i j D (FirstTwo U i j ∪ insert Z L) := by
  obtain ⟨ft,c⟩ := FirstTwo.size u hi hj ne
  refine ⟨inside,small,used,?_,?_,subset_union_left,?_,?_⟩
  · intro R hr
    rcases mem_union.mp hr with x|x
    · exact ft _ x
    rcases mem_insert.mp x with rfl|a
    · exact z
    exact uc _ a
  · have := card_union_le (FirstTwo U i j) (insert Z L)
    have := card_insert_le Z L
    omega
  · intro l hl T b
    exact (groups l hl T b).mono (union_subset_union (Subset.refl _) (subset_insert ..))
  · intro T t lt hit
    by_cases q : U = T
    · rw [← q]
      exact (FirstTwo.base u hi hj ne).mono subset_union_left
    obtain ⟨b,hb,w,wo,rfl⟩ := swap_form u (sz _ t) hit q
    by_cases bi : b = i
    · subst b
      exact (left w (mem_tips.mpr ⟨wo,t,lt⟩)).mono subset_union_right
    by_cases bj : b = j
    · subst b
      exact (right w (mem_tips.mpr ⟨wo,t,lt⟩)).mono subset_union_right
    exact ((FirstTwo.direction u hi hj ne bi bj).extend
      (subset_insert w _)).mono subset_union_left

/-- The two prescribed directions use at most three paired groups.
The single pivot replaces repeated greedy deletion. -/
theorem Choices.prescription (h : Choices F M s G) (sz : Uniform 4 F)
    (two : ∀ l ∈ s, (G l).card ≤ 2)
    (rs : r ∈ s) (one : G r = {U})
    (hi : i ∈ U) (hj : j ∈ U) (ne : i ≠ j) :
    ∃ D L, Order F s G r U i j D L := by
  classical
  have u := sz U (h.valid r rs (by rw [one];simp))
  by_cases a : (tips F s G r U j).Nonempty
  · obtain ⟨t,ht,ok⟩ := good_pivot (tips F s G r U i) _ a
    obtain ⟨D,sb,c,use,L,uc,cl,pay,hh⟩ := h.helpers sz two rs one hi hj ne ht
    rcases ok with t0|sub
    · refine ⟨D,_,finish_order sz u hi hj ne D sb c use L uc cl hh (U.erase j)
        (by rw [card_erase_of_mem hj,u]) ?_ ?_⟩
      · intro w hw
        have d : w ≠ t := fun e => t0 (e ▸ hw)
        exact (pay_same_tip _ (pay w (mem_erase.mpr ⟨d,hw⟩))).1.mono (subset_insert ..)
      · exact fun w _ => ⟨_,mem_insert_self ..,subset_insert ..⟩
    · let Z := insert t ((U.erase i).erase j)
      have tz : t ∉ (U.erase i).erase j := fun b =>
        (mem_tips.mp ht).1 (mem_of_mem_erase (mem_of_mem_erase b))
      have z : Z.card = 3 := by
        unfold Z
        rw [card_insert_of_notMem tz,card_complement_pair u hi hj ne]
      have p (w) (hw : w ∈ tips F s G r U i) :
          insert w ((U.erase i).erase j) ∈ insert Z L := by
        by_cases e : w = t
        · subst w; exact mem_insert_self ..
        exact mem_insert_of_mem (pay w (mem_erase.mpr ⟨e,hw⟩))
      exact ⟨D,_,finish_order sz u hi hj ne D sb c use L uc cl hh Z z
        (fun w hw => (pay_same_tip _ (p w hw)).1)
        (fun w hw => (pay_same_tip _ (p w (sub hw))).2)⟩
  · refine ⟨∅,_,finish_order sz u hi hj ne ∅ (empty_subset _) (by simp)
      (by simp) ∅ (by simp [Uniform]) (by simp) (by simp) (U.erase i)
      (by rw [card_erase_of_mem hi,u]) ?_ ?_⟩
    · exact fun w _ => ⟨_,mem_insert_self ..,subset_insert ..⟩
    · exact fun w hw => (a ⟨w,hw⟩).elim

end Sauer.Products
