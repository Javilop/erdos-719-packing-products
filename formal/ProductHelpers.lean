import ProductPivot

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Products
variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]
variable {F M X Y C : Family α} {U V T P Q : Finset α} {s : Finset ι}

variable {G : ι → Family α} {r : ι} {i j w t : α}

def Paid (C : Family α) (T : Finset α) := ∃ A ∈ C, A ⊆ T

def FirstTwo (U : Finset α) (i j : α) : Family α :=
  ((U.erase i).erase j).image (fun a => ({a,j,i} : Finset α))

omit [DecidableEq α] [DecidableEq ι] in
lemma Paid.mono {L : Family α} (z : Paid C T) (sub : C ⊆ L) : Paid L T :=
  let ⟨A,a,b⟩ := z
  ⟨A,sub a,b⟩

omit [DecidableEq α] [DecidableEq ι] in
lemma Paid.extend (a : T ⊆ V) (z : Paid C T) : Paid C V :=
  let ⟨A,b,d⟩ := z
  ⟨A,b,d.trans a⟩

/-- All the pairs of first-list tips with the pivot in the second list
require distinct groups. Each such pair can be paid independently. -/
theorem Choices.helpers (h : Choices F M s G) (sz : Uniform 4 F)
    (two : ∀ l ∈ s, (G l).card ≤ 2)
    (rs : r ∈ s) (one : G r = {U})
    (hi : i ∈ U) (hj : j ∈ U) (ne : i ≠ j)
    (ht : t ∈ tips F s G r U j) :
    ∃ D ⊆ s, D.card ≤ 3 ∧ (∀ l ∈ D, (G l).card = 2 ∧
        ({i,j} : Finset α) ∈ blockKeys U (G l)) ∧
      ∃ L : Family α, Uniform 3 L ∧ L.card ≤ 3 * D.card ∧
        (∀ w ∈ (tips F s G r U i).erase t, insert w ((U.erase i).erase j) ∈ L) ∧
        ∀ l ∈ D, ∀ T, (∀ Z ∈ G l, Touch T Z) → Paid (FirstTwo U i j ∪ L) T := by
  classical
  let A := (tips F s G r U i).erase t
  obtain ⟨t0,tf,tl⟩ := mem_tips.mp ht
  have ur : U ∈ G r := by rw [one];simp
  have u := sz U (h.valid r rs ur)
  have f (e : A) := mem_tips.mp (mem_of_mem_erase e.property)
  have d (e : A) : t ≠ (e : α) := (mem_erase.mp e.property).1.symm
  have ex (e : A) := h.witness tf (f e).2.1
    (swap_avoid hi ne.symm t0 (f e).1 (d e)) tl (f e).2.2
  choose L ls lr P hp Q hq dif po pn qo qn using ex
  have ends (e : A) : G (L e) = {P e,Q e} := by
    refine (eq_of_subset_of_card_le
      (insert_subset (hp e) (singleton_subset_iff.mpr (hq e))) ?_).symm
    simpa [dif e] using two _ (ls e)
  have cp (e : A) := sz _ (h.valid _ (ls e) (hp e))
  have cq (e : A) := sz _ (h.valid _ (ls e) (hq e))
  have ap (e : A) := h.separate _ rs _ (ls e) (lr e).symm U ur _ (hp e)
  have aq (e : A) := h.separate _ rs _ (ls e) (lr e).symm U ur _ (hq e)
  have inj : Function.Injective L := by
    intro a b eq
    obtain ⟨p,q⟩ := recover_ends (ends a) (eq.symm ▸ ends b : G (L a) = {P b,Q b})
      (po a) (pn a) (po b) (pn b)
    obtain ⟨H,hh,x,x0,y,y0,e₁,e₂⟩ := det_ends (cp a) (cq a)
      (h.one_position (hp a) (hq a) (ls a))
    exact Subtype.ext (witness_unique hh x0 y0 u hj hi ne.symm t0 (f a).1 (d a)
      (by rw [e₁];exact ap a) (by rw [e₂];exact aq a)
      (by rw [e₁];exact po a) (by rw [e₂];exact qo a)
      (by rw [e₂];exact pn a) (by rw [e₁];exact qn a)
      hi ne.symm (f b).1 (d b) (by rw [e₂,← q];exact qo b)
        (by rw [e₁,← p];exact qn b)).2
  have spec (a : A) : ({i,j} : Finset α) ∈ blockKeys U (G (L a)) ∧
      ∃ C : Family α, Uniform 3 C ∧ C.card ≤ 3 ∧ insert a.val ((U.erase i).erase j) ∈ C ∧
        ∀ T, (∀ Z ∈ G (L a), Touch T Z) → Paid (FirstTwo U i j ∪ C) T := by
    obtain ⟨H,hh,x,x0,y,y0,e₁,e₂⟩ := det_ends (cq a) (cp a)
      (h.one_position (hq a) (hp a) (ls a))
    have X : ¬ Touch U (insert x H) := by rw [e₁];exact aq a
    have Y : ¬ Touch U (insert y H) := by rw [e₂];exact ap a
    have m := key_of_witness hh x0 y0 u hi hj ne (f a).1 t0 (d a).symm X Y
      (by rw [e₁];exact qo a) (by rw [e₂];exact po a)
      (by rw [e₂];exact qn a) (by rw [e₁];exact pn a)
    obtain ⟨C,c,k,_,g,z⟩ := witness_pay hh x0 y0 u hi hj ne (f a).1 t0 (d a).symm X Y
      (by rw [e₁];exact qo a) (by rw [e₂];exact po a)
      (by rw [e₂];exact qn a) (by rw [e₁];exact pn a)
    refine ⟨?_,C,c,k,g,?_⟩
    · rw [← m,e₁,e₂,key_symm]
      exact mem_blockKeys (dif a) (ends a)
    · intro T ht'
      rcases z T (by rw [e₁]; exact ht' _ (hq a)) (by rw [e₂]; exact ht' _ (hp a))
        with ⟨b,hb,hb'⟩|⟨B,hB,hB'⟩
      · exact ⟨_,mem_union_left _ (mem_image.mpr ⟨b,hb,rfl⟩),hb'⟩
      · exact ⟨_,mem_union_right _ hB,hB'⟩
  choose C uc cc wc hc using fun a => (spec a).2
  let D := univ.image L
  have k : D.card = A.card := by
    rw [show D = univ.image L from rfl,card_image_of_injective _ inj]
    simp
  refine ⟨D,image_subset_iff.mpr (fun a _ => ls a),k.le.trans
    (h.pivot_size sz two rs one hi hj ne ht),?_,univ.biUnion C,?_,?_,?_,?_⟩
  · intro l hl
    obtain ⟨a,_,rfl⟩ := mem_image.mp hl
    exact ⟨by rw [ends]; simp [dif a],(spec a).1⟩
  · intro R hr
    obtain ⟨a,_,ha⟩ := mem_biUnion.mp hr
    exact uc a R ha
  · refine card_biUnion_le.trans ((sum_le_sum (g := fun _ => 3) fun a _ => cc a).trans ?_)
    simp [k,mul_comm]
  · intro w hw
    exact mem_biUnion.mpr ⟨⟨w,hw⟩,mem_univ _,wc _⟩
  · intro l hl T b
    obtain ⟨a,_,rfl⟩ := mem_image.mp hl
    refine (hc a T b).mono (union_subset_union (Subset.refl _) ?_)
    intro R hr
    exact mem_biUnion.mpr ⟨a,mem_univ _,hr⟩

end Sauer.Products
