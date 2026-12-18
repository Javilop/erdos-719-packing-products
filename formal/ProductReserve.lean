import ProductForms

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Products
variable {α : Type*} [DecidableEq α]
variable {F M X Y C : Family α} {U V T P Q : Finset α}

variable {x y i j w t : α} {H B : Finset α}

/-- In form B the row U has already paid {a,i,j}. The prescribed
face B+w therefore fits in the three payments for the paired group. -/
theorem prescribe_b {a : α} (b : B.card = 2) (w0 : w ∉ B)
    (n : H.card = 3) (e : H = {a,w,t}) (x0 : x ∉ H) (y0 : y ∉ H) :
    ∃ L : Family α, Uniform 3 L ∧ L.card ≤ 3 ∧ H ∈ L ∧ insert w B ∈ L ∧
      ∀ T, Touch T (insert x H) → Touch T (insert y H) →
        ({a,x,y} : Finset α) ⊆ T ∨ ∃ U ∈ L, U ⊆ T := by
  have wt : w ≠ t := by
    intro eq
    have z := card_insert_le a ({t} : Finset α)
    rw [card_singleton] at z
    rw [e,eq, insert_eq_of_mem (mem_singleton_self t)] at n
    omega
  let L : Family α := {H,insert w B,{x,w,t}}
  have z₁ : H ∈ L := by simp [L]
  have z₂ : insert w B ∈ L := by simp [L]
  have z₃ : ({x,w,t} : Finset α) ∈ L := by simp [L]
  have ad : a ∈ H := by simp [e]
  have wd : w ∈ H := by simp [e]
  have td : t ∈ H := by simp [e]
  refine ⟨L,?_,?_,z₁,z₂,?_⟩
  · intro U u
    simp only [L, mem_insert, mem_singleton] at u
    rcases u with rfl | rfl | rfl
    · exact n
    · rw [card_insert_of_notMem w0,b]
    · have xw : x ≠ w := fun f => x0 (f ▸ wd)
      have xt : x ≠ t := fun f => x0 (f ▸ td)
      simp [xw,xt,wt]
  · have c := card_insert_le H ({insert w B, {x,w,t}} : Family α)
    have d := card_insert_le (insert w B) ({{x,w,t}} : Family α)
    rw [card_singleton] at d
    unfold L
    omega
  · intro T p q
    by_cases ok : H ⊆ T
    · exact Or.inr ⟨H,z₁,ok⟩
    obtain ⟨v,hv,vt⟩ := Finset.not_subset.mp ok
    have xt : x ∈ T := p.symm.keep (mem_insert_of_mem hv) vt (mem_insert_self ..)
      (fun r => x0 (r ▸ hv))
    have yt : y ∈ T := q.symm.keep (mem_insert_of_mem hv) vt (mem_insert_self ..)
      (fun r => y0 (r ▸ hv))
    by_cases aa : a ∈ T
    · exact Or.inl (insert_subset aa (insert_subset xt (singleton_subset_iff.mpr yt)))
    have aw : w ≠ a := by
      intro eq
      have z := card_insert_le a ({t} : Finset α)
      rw [e,eq,insert_idem] at n
      simp only [card_singleton] at z
      omega
    have ta : t ≠ a := by
      intro eq
      have h' : H = {w,t} := by rw [e]; ext; rw [eq]; simp
      simp [h',wt] at n
    exact Or.inr ⟨_,z₃,insert_subset xt (insert_subset
      (p.symm.keep (mem_insert_of_mem ad) aa (mem_insert_of_mem wd) aw)
      (singleton_subset_iff.mpr
        (p.symm.keep (mem_insert_of_mem ad) aa (mem_insert_of_mem td) ta)))⟩

/-- A witness pays for the chosen tip in both free directions.
Every face of U through i and j has already been paid. -/
theorem witness_pay (h : H.card = 3) (x0 : x ∉ H) (y0 : y ∉ H)
    (u : U.card = 4) (hi : i ∈ U) (hj : j ∈ U) (ne : i ≠ j)
    (w0 : w ∉ U) (t0 : t ∉ U) (wt : w ≠ t)
    (px : ¬ Touch U (insert x H)) (qy : ¬ Touch U (insert y H))
    (p : Touch (swapOne U i w) (insert x H))
    (q : Touch (swapOne U j t) (insert y H))
    (pn : ¬ Touch (swapOne U i w) (insert y H))
    (qn : ¬ Touch (swapOne U j t) (insert x H)) :
    ∃ L : Family α, Uniform 3 L ∧ L.card ≤ 3 ∧ H ∈ L ∧ insert w ((U.erase i).erase j) ∈ L ∧
      ∀ T, Touch T (insert x H) → Touch T (insert y H) →
        (∃ a ∈ (U.erase i).erase j, ({a,j,i} : Finset α) ⊆ T) ∨ ∃ V ∈ L, V ⊆ T := by
  have b : ((U.erase i).erase j).card = 2 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨ne.symm,hj⟩),card_erase_of_mem hi,u]
  rcases forms h x0 y0 u hi hj ne w0 t0 wt px qy p q pn qn with
    ⟨xw,yt,z⟩ | ⟨xj,yi,a,ha,e⟩
  · subst x y
    have c : (U.erase i).erase j ⊆ H := z ▸ inter_subset_left
    obtain ⟨L,un,lt,o,v,cov⟩ := prescribe h x0 y0 wt c b
    exact ⟨L,un,lt,o,v,fun T f g => Or.inr (cov T f g)⟩
  · subst x y
    have r : w ∉ (U.erase i).erase j := fun z => w0 (mem_of_mem_erase (mem_of_mem_erase z))
    obtain ⟨L,un,lt,o,v,cov⟩ := prescribe_b b r h e x0 y0
    exact ⟨L,un,lt,o,v,fun T f g => (cov T f g).imp_left fun a' => ⟨a,ha,a'⟩⟩

end Sauer.Products
