import ProductThree

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Products
variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]
variable {F M X Y C : Family α} {U V T P Q : Finset α} {s : Finset ι}

variable {x y i j w t j' t' : α} {H : Finset α}
variable {G : ι → Family α} {r : ι}

omit [DecidableEq ι] in
lemma det_ends (p : P.card = 4) (q : Q.card = 4) (c : Touch P Q) :
    ∃ H, H.card = 3 ∧ ∃ x ∉ H, ∃ y ∉ H, insert x H = P ∧ insert y H = Q := by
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
  exact ⟨H,h,x,hx,y,hy,rfl,rfl⟩

omit [DecidableEq ι] in
lemma recover_ends {P' Q' : Finset α}
    (gg : G r = {P,Q}) (gg' : G r = {P',Q'})
    (p : Touch T P) (pn : ¬ Touch T Q)
    (p' : Touch T P') (pn' : ¬ Touch T Q') :
    P' = P ∧ Q' = Q := by
  have a : P' ∈ G r := by rw [gg']; simp
  have b : Q' ∈ G r := by rw [gg']; simp
  rw [gg,mem_insert,mem_singleton] at a b
  exact ⟨a.resolve_right (fun e => pn (e ▸ p')),b.resolve_left (fun e => pn' (e.symm ▸ p))⟩

lemma Choices.one_position (h : Choices F M s G) {l : ι}
    (p : P ∈ G l) (q : Q ∈ G l) (hL : l ∈ s) :
    Touch P Q := by
  by_contra a
  have ne : P ≠ Q := fun e => a (e ▸ self_touch P)
  have sub : ({P,Q} : Family α) ⊆ F :=
    insert_subset (h.valid l hL p) (singleton_subset_iff.mpr (h.valid l hL q))
  have pack : Packed ({P,Q} : Family α) :=
    Packed.add (by simp [Packed]) (by simpa using (show ¬ Touch Q P from fun z => a z.symm))
  obtain ⟨j,hj,ji,hit⟩ := h.more sub pack {l} (by simp [ne])
  obtain ⟨V,v⟩ := h.nonempty j hj
  obtain ⟨W,a',t⟩ := hit V v
  have d : W ∈ G l := (show ({P,Q} : Family α) ⊆ G l from
    insert_subset p (singleton_subset_iff.mpr q)) a'
  exact h.separate j hj l hL (by simpa using ji) _ v _ d t

/-- A fixed local swap has at most three opposing compatible
local swaps. This is the list inequality of Section 4. -/
theorem Choices.list_bound (h : Choices F M s G) (sz : Uniform 4 F)
    (two : ∀ l ∈ s, (G l).card ≤ 2)
    (rs : r ∈ s) (one : G r = {U})
    (hi : i ∈ U) (w0 : w ∉ U)
    (inF : swapOne U i w ∈ F) (loc : Local s G r (swapOne U i w))
    (A : Finset (α × α))
    (comp : ∀ e ∈ A, e.1 ∈ U ∧ e.2 ∉ U ∧ i ≠ e.1 ∧ w ≠ e.2 ∧
       swapOne U e.1 e.2 ∈ F ∧ Local s G r (swapOne U e.1 e.2)) :
    A.card ≤ 3 := by
  classical
  have ur : U ∈ G r := by rw [one];simp
  have u := sz U (h.valid r rs ur)
  have ex (e : A) := h.witness inF (comp e e.property).2.2.2.2.1
    (swap_avoid (comp e e.property).1 (comp e e.property).2.2.1 w0
      (comp e e.property).2.1 (comp e e.property).2.2.2.1)
    loc (comp e e.property).2.2.2.2.2
  choose L ls lr P hp Q hq dif po pn qo qn using ex
  have ends (e : A) : G (L e) = {P e,Q e} := by
    refine (eq_of_subset_of_card_le
      (insert_subset (hp e) (singleton_subset_iff.mpr (hq e))) ?_).symm
    simpa [dif e] using two _ (ls e)
  have cp (e : A) := sz _ (h.valid _ (ls e) (hp e))
  have cq (e : A) := sz _ (h.valid _ (ls e) (hq e))
  have ap (e : A) := h.separate _ rs _ (ls e) (lr e).symm U ur _ (hp e)
  have aq (e : A) := h.separate _ rs _ (ls e) (lr e).symm U ur _ (hq e)
  have inj (a b : A) (hit : Touch (P a) (P b)) : a = b := by
    have eq : L a = L b := by
      by_contra n
      exact h.separate _ (ls a) _ (ls b) n _ (hp a) _ (hp b) hit
    obtain ⟨p,q⟩ := recover_ends (ends a) (eq.symm ▸ ends b : G (L a) = {P b,Q b})
      (po a) (pn a) (po b) (pn b)
    obtain ⟨H,hh,x,x0,y,y0,e₁,e₂⟩ := det_ends (cp a) (cq a)
      (h.one_position (hp a) (hq a) (ls a))
    obtain ⟨ja,ta,ia,wa,_⟩ := comp a a.property
    obtain ⟨jb,tb,ib,wb,_⟩ := comp b b.property
    apply Subtype.ext
    apply Prod.ext
    all_goals
      have z := witness_unique hh x0 y0 u hi ja ia w0 ta wa
        (by rw [e₁];exact ap a) (by rw [e₂];exact aq a)
        (by rw [e₁];exact po a) (by rw [e₂];exact qo a)
        (by rw [e₂];exact pn a) (by rw [e₁];exact qn a)
        jb ib tb wb (by rw [e₂,← q];exact qo b) (by rw [e₁,← p];exact qn b)
      first | exact z.1 | exact z.2
  have z := three_contacts u hi w0 (A := univ) P
    (fun a _ => cp a) (fun a _ => ap a) (fun a _ => po a) (fun a _ b _ => inj a b)
  simpa using z

end Sauer.Products
