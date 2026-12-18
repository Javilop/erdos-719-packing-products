import ProductList

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Products
variable {α : Type*} [DecidableEq α]
variable {F M X Y C : Family α} {U V T P Q : Finset α}

variable {H : Finset α} {x y i j w t : α}

/-- A group in a prescription determines the unordered forbidden pair
of directions, without needing to identify either of its tips. -/
def key (U P Q : Finset α) : Finset α :=
  if P ∩ U = Q ∩ U then U \ (P ∩ U)
  else ((P ∩ U) \ Q) ∪ ((Q ∩ U) \ P)

lemma key_symm : key U P Q = key U Q P := by
  unfold key
  by_cases e : P ∩ U = Q ∩ U
  · rw [if_pos e,if_pos e.symm,e]
  · rw [if_neg e,if_neg (Ne.symm e),union_comm]

theorem key_of_witness (h : H.card = 3) (x0 : x ∉ H) (y0 : y ∉ H)
    (u : U.card = 4) (hi : i ∈ U) (hj : j ∈ U) (ne : i ≠ j)
    (w0 : w ∉ U) (t0 : t ∉ U) (wt : w ≠ t)
    (px : ¬ Touch U (insert x H)) (qy : ¬ Touch U (insert y H))
    (p : Touch (swapOne U i w) (insert x H))
    (q : Touch (swapOne U j t) (insert y H))
    (pn : ¬ Touch (swapOne U i w) (insert y H))
    (qn : ¬ Touch (swapOne U j t) (insert x H)) :
    key U (insert x H) (insert y H) = {i,j} := by
  rcases forms h x0 y0 u hi hj ne w0 t0 wt px qy p q pn qn with
    ⟨xw,yt,z⟩ | ⟨xj,yi,_,_,_⟩
  · subst x y
    have a : insert w H ∩ U = H ∩ U := by
      ext k
      simp only [mem_inter,mem_insert]
      grind
    have b : insert t H ∩ U = H ∩ U := by
      ext k
      simp only [mem_inter,mem_insert]
      grind
    rw [key,a,b,if_pos rfl,z]
    ext k
    simp only [mem_sdiff,mem_erase,mem_insert,mem_singleton]
    grind
  · subst x y
    have n : insert j H ∩ U ≠ insert i H ∩ U := by
      intro e
      have m : j ∈ insert j H ∩ U := mem_inter.mpr ⟨mem_insert_self ..,hj⟩
      rw [e] at m
      exact (mem_insert.mp (mem_inter.mp m).1).elim ne.symm x0
    rw [key,if_neg n]
    ext z
    simp only [mem_union,mem_inter,mem_sdiff,mem_insert,mem_singleton]
    grind

theorem key_of_pair {P' Q' : Finset α} (d : P ≠ Q)
    (e : ({P,Q} : Family α) = {P',Q'}) : key U P Q = key U P' Q' := by
  have a : P ∈ ({P',Q'} : Family α) := e ▸ mem_insert_self ..
  have b : Q ∈ ({P',Q'} : Family α) := by rw [← e]; simp
  simp only [mem_insert,mem_singleton] at a b
  rcases a with rfl|rfl <;> rcases b with h|h
  · exact (d h.symm).elim
  · rw [h]
  · rw [h,key_symm]
  · exact (d h.symm).elim

/-- This set has at most one element, even at positions never used as witnesses. -/
def blockKeys (U : Finset α) (Y : Family α) : Family α :=
  (Y ×ˢ Y).filter (fun a => a.1 ≠ a.2 ∧ Y = {a.1,a.2}) |>.image
    (fun a => key U a.1 a.2)

lemma mem_blockKeys (d : P ≠ Q) (eq : Y = {P,Q}) : key U P Q ∈ blockKeys U Y := by
  refine mem_image.mpr ⟨(P,Q),mem_filter.mpr ⟨?_,d,eq⟩,rfl⟩
  rw [eq]
  simp

lemma blockKeys_size : (blockKeys U Y).card ≤ 1 := by
  apply card_le_one.mpr
  intro A a B b
  obtain ⟨⟨P,Q⟩,m,rfl⟩ := mem_image.mp a
  obtain ⟨⟨P',Q'⟩,m',rfl⟩ := mem_image.mp b
  exact key_of_pair (mem_filter.mp m).2.1
    ((mem_filter.mp m).2.2.symm.trans (mem_filter.mp m').2.2)

end Sauer.Products
