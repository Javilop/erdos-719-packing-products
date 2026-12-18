import ProductKey

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Products
variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]
variable {F M X Y C : Family α} {U V T P Q : Finset α} {s : Finset ι}

variable {G : ι → Family α} {r : ι} {i j w t : α}

open scoped Classical in
def tips (F : Family α) (s : Finset ι) (G : ι → Family α) (r : ι)
    (U : Finset α) (i : α) : Finset α :=
  (F.biUnion id).filter fun w =>
    w ∉ U ∧ swapOne U i w ∈ F ∧ Local s G r (swapOne U i w)

omit [DecidableEq ι] in
lemma mem_tips :
    w ∈ tips F s G r U i ↔ w ∉ U ∧ swapOne U i w ∈ F ∧ Local s G r (swapOne U i w) := by
  classical
  constructor
  · intro h
    exact (mem_filter.mp h).2
  · intro h
    exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨_,h.2.1,mem_insert_self ..⟩,h⟩

/-- If the second list is nonempty, pivot at one of its tips.
At most three other tips of the first list need assistance. -/
theorem Choices.pivot_size (h : Choices F M s G) (sz : Uniform 4 F)
    (two : ∀ l ∈ s, (G l).card ≤ 2)
    (rs : r ∈ s) (one : G r = {U})
    (hi : i ∈ U) (hj : j ∈ U) (ne : i ≠ j)
    (ht : t ∈ tips F s G r U j) :
    ((tips F s G r U i).erase t).card ≤ 3 := by
  obtain ⟨t0,tf,tl⟩ := mem_tips.mp ht
  let A := (tips F s G r U i).erase t
  let p : α → α × α := fun w => (i,w)
  have n := h.list_bound sz two rs one hj t0 tf tl (A.image p) (by
    intro e he
    obtain ⟨w,hw,rfl⟩ := mem_image.mp he
    obtain ⟨wt,a⟩ := mem_erase.mp hw
    obtain ⟨w0,wf,wl⟩ := mem_tips.mp a
    exact ⟨hi,w0,ne.symm,wt.symm,wf,wl⟩)
  rw [card_image_of_injective A (show Function.Injective p from
    fun a b e => congrArg Prod.snd e)] at n
  exact n

omit [DecidableEq ι] in
lemma good_pivot (A B : Finset α) (hb : B.Nonempty) :
    ∃ t ∈ B, t ∉ A ∨ B ⊆ A := by
  by_cases z : B ⊆ A
  · obtain ⟨t,ht⟩ := hb
    exact ⟨t,ht,Or.inr z⟩
  obtain ⟨t,ht,not⟩ := Finset.not_subset.mp z
  exact ⟨t,ht,Or.inl not⟩

omit [DecidableEq ι] in
lemma swap_form (u : U.card = 4) (q : T.card = 4) (hit : Touch U T) (n : U ≠ T) :
    ∃ i ∈ U, ∃ w ∉ U, T = swapOne U i w := by
  obtain ⟨i,hi,it⟩ := vanish (u.trans q.symm) n
  obtain ⟨w,hw,wo⟩ := vanish (q.trans u.symm) n.symm
  exact ⟨i,hi,w,wo,(eq_of_subset_of_card_le
    (insert_subset hw (hit.side hi it)) (by rw [q]; exact (swap_size u hi wo).ge)).symm⟩

end Sauer.Products
