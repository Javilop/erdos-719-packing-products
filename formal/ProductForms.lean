import ProductGeometry

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Products
variable {α : Type*} [DecidableEq α]
variable {F M X Y C : Family α} {U V T P Q : Finset α}

variable {x y i j w t : α} {H B : Finset α}

lemma common_count (x0 : x ∉ H) :
    (insert x H ∩ U).card = (H ∩ U).card + if x ∈ U then 1 else 0 := by
  by_cases h : x ∈ U
  · have e : insert x H ∩ U = insert x (H ∩ U) := by
      ext z
      by_cases ze : z = x <;> simp [ze,h]
    rw [e,card_insert_of_notMem (fun m => x0 (mem_inter.mp m).1),if_pos h]
  · have e : insert x H ∩ U = H ∩ U := by
      ext z
      by_cases ze : z = x <;> simp [ze,h]
    simp [e,h]

/-- The two possible witnesses for a pair of different labels
and different tips. Orientation starts at the end touching i. -/
theorem forms (h : H.card = 3) (x0 : x ∉ H) (y0 : y ∉ H)
    (u : U.card = 4) (hi : i ∈ U) (hj : j ∈ U) (ne : i ≠ j)
    (w0 : w ∉ U) (t0 : t ∉ U) (wt : w ≠ t)
    (px : ¬ Touch U (insert x H)) (qy : ¬ Touch U (insert y H))
    (p : Touch (swapOne U i w) (insert x H))
    (q : Touch (swapOne U j t) (insert y H))
    (pn : ¬ Touch (swapOne U i w) (insert y H))
    (qn : ¬ Touch (swapOne U j t) (insert x H)) :
    (x = w ∧ y = t ∧ H ∩ U = (U.erase i).erase j) ∨
    (x = j ∧ y = i ∧ ∃ a ∈ (U.erase i).erase j, H = {a,w,t}) := by
  have xs := side_tip h x0 y0 u hi hj w0 t0 p pn q qn
  have ys := side_tip h y0 x0 u hj hi t0 w0 q qn p pn
  obtain ⟨px',wp,ip⟩ := omit_in u (by rw [card_insert_of_notMem x0,h]) hi w0 px p
  obtain ⟨qy',tq,jq⟩ := omit_in u (by rw [card_insert_of_notMem y0,h]) hj t0 qy q
  rw [common_count x0] at px'
  rw [common_count y0] at qy'
  have all : H ∩ U ⊆ (U.erase i).erase j := by
    intro z hz
    obtain ⟨zh,zu⟩ := mem_inter.mp hz
    exact mem_erase.mpr ⟨fun e => jq (mem_insert_of_mem (e ▸ zh)),
      mem_erase.mpr ⟨fun e => ip (mem_insert_of_mem (e ▸ zh)),zu⟩⟩
  rcases xs with rfl | rfl <;> rcases ys with rfl | rfl
  · left
    refine ⟨rfl,rfl,eq_of_subset_of_card_le all ?_⟩
    rw [card_erase_of_mem (mem_erase.mpr ⟨ne.symm,hj⟩),card_erase_of_mem hi,u]
    rw [if_neg w0] at px'
    omega
  · rw [if_neg w0] at px'
    rw [if_pos hi] at qy'
    omega
  · rw [if_pos hj] at px'
    rw [if_neg t0] at qy'
    omega
  right
  rw [if_pos hj] at px'
  obtain ⟨a,ma⟩ := card_pos.mp (show 0 < (H ∩ U).card by omega)
  have au := (mem_inter.mp ma).2
  have aw : a ≠ w := fun e => w0 (e ▸ au)
  have at' : a ≠ t := fun e => t0 (e ▸ au)
  have wh := (mem_insert.mp wp).resolve_left (fun e => w0 (e.symm ▸ hj))
  have th := (mem_insert.mp tq).resolve_left (fun e => t0 (e.symm ▸ hi))
  exact ⟨rfl,rfl,a,all ma,(eq_of_subset_of_card_le (insert_subset (mem_inter.mp ma).1
    (insert_subset wh (singleton_subset_iff.mpr th))) (by simp [wt,aw,at',h])).symm⟩

end Sauer.Products
