import Regions

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Products
variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]
variable {F M X Y C : Family α} {U V T P Q : Finset α} {s : Finset ι}

/- A paired group is represented by its common triple and its two tips. -/
variable {H B : Finset α} {x y : α}

/-- Section 2, including the prescribed face. -/
theorem prescribe (n : H.card = 3) (hx : x ∉ H) (hy : y ∉ H) (ne : x ≠ y)
    (b : B ⊆ H) (sz : B.card = 2) :
    ∃ L : Family α, Uniform 3 L ∧ L.card ≤ 3 ∧ H ∈ L ∧ insert x B ∈ L ∧
      ∀ T, Touch T (insert x H) → Touch T (insert y H) → ∃ U ∈ L, U ⊆ T := by
  obtain ⟨h,hh,hn⟩ : ∃ h ∈ H, h ∉ B := by
    by_contra! h
    have := card_le_card h
    omega
  have xh : x ≠ h := fun h' => hx (h' ▸ hh)
  have yh : y ≠ h := fun h' => hy (h' ▸ hh)
  let L : Family α := {H, insert x B, {h,x,y}}
  have z₁ : H ∈ L := by simp [L]
  have z₂ : insert x B ∈ L := by simp [L]
  have z₃ : ({h,x,y} : Finset α) ∈ L := by simp [L]
  refine ⟨L,?_,?_,z₁,z₂,?_⟩
  · intro U u
    simp only [L, mem_insert, mem_singleton] at u
    rcases u with rfl | rfl | rfl
    · exact n
    · rw [card_insert_of_notMem (fun a => hx (b a)),sz]
    · simp [ne,Ne.symm xh,Ne.symm yh]
  · have c := card_insert_le H ({insert x B, {h,x,y}} : Family α)
    have d := card_insert_le (insert x B) ({{h,x,y}} : Family α)
    rw [card_singleton] at d
    unfold L
    omega
  · intro T p q
    by_cases ok : H ⊆ T
    · exact ⟨H,z₁,ok⟩
    obtain ⟨v,hv,vt⟩ := Finset.not_subset.mp ok
    have xt : x ∈ T := p.symm.keep (mem_insert_of_mem hv) vt (mem_insert_self ..)
      (fun e => hx (e ▸ hv))
    have yt : y ∈ T := q.symm.keep (mem_insert_of_mem hv) vt (mem_insert_self ..)
      (fun e => hy (e ▸ hv))
    by_cases ht : h ∈ T
    · exact ⟨_,z₃,insert_subset ht (insert_subset xt (singleton_subset_iff.mpr yt))⟩
    refine ⟨_,z₂,insert_subset xt ?_⟩
    intro w hw
    exact p.symm.keep (mem_insert_of_mem hh) ht (mem_insert_of_mem (b hw))
      (fun e => hn (e ▸ hw))

/-- All common contacts of the two ends are covered. -/
theorem paired_payment (n : H.card = 3) (hx : x ∉ H) (hy : y ∉ H) (ne : x ≠ y) :
    ∃ L : Family α, Uniform 3 L ∧ L.card ≤ 3 ∧
      ∀ T, Touch T (insert x H) → Touch T (insert y H) → ∃ U ∈ L, U ⊆ T := by
  obtain ⟨B,hb,bs⟩ := le_card_iff_exists_subset_card.mp (show 2 ≤ H.card by omega)
  obtain ⟨L,u,c,_,_,ok⟩ := prescribe n hx hy ne hb bs
  exact ⟨L,u,c,ok⟩

/-- Two distinct four-sets with a common triple give the same payment. -/
theorem ends_payment (p : P.card = 4) (q : Q.card = 4) (ne : P ≠ Q)
    (c : Touch P Q) :
    ∃ L : Family α, Uniform 3 L ∧ L.card ≤ 3 ∧
      ∀ T, Touch T P → Touch T Q → ∃ U ∈ L, U ⊆ T := by
  obtain ⟨H,h,sub,inc⟩ := c.common (k := 3) p
  have extra : ∀ R : Finset α, R.card = 4 → H ⊆ R → ∃ z ∉ H, insert z H = R := by
    intro R r hr
    obtain ⟨z,hz,zw⟩ : ∃ z ∈ R, z ∉ H := by
      by_contra! a
      have := card_le_card a
      omega
    exact ⟨z,zw,eq_of_subset_of_card_le (insert_subset hz hr)
      (by rw [card_insert_of_notMem zw, h, r])⟩
  obtain ⟨x,hx,rfl⟩ := extra P p sub
  obtain ⟨y,hy,rfl⟩ := extra Q q inc
  exact paired_payment h hx hy (fun e => ne (by rw [e]))

end Sauer.Products
