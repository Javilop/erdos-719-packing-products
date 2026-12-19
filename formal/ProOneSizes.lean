import ProOneTheorem

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Products.Main
variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]
variable {F M C L X Y : Family α} {s D J Z R : Finset ι} {G : ι → Family α}
variable {U V T P Q A B E H O W U' H' T' : Finset α}
variable {r b l g m n : ι}
variable {i j k v z a x y w t h u f p q d c o j' i' x' y' : α}

omit [DecidableEq ι] in
theorem triple (u : U.card = 4) (v : V.card = 4) :
    Touch U V ↔ 3 ≤ (U ∩ V).card := by
  have := card_sdiff_add_card_inter U V
  have := card_sdiff_comm (u.trans v.symm)
  unfold Touch
  omega

omit [DecidableEq ι] in
theorem packing_size (u : Uniform 4 F) (z : ∀ r ∈ s, (G r).Nonempty)
    (v : ∀ r ∈ s, G r ⊆ F)
    (d : ∀ r ∈ s, ∀ b ∈ s, r ≠ b → ∀ A ∈ G r, ∀ B ∈ G b, (A ∩ B).card ≤ 2)
    (mx : ∀ L ⊆ F, (∀ A ∈ L, ∀ B ∈ L, A ≠ B → (A ∩ B).card ≤ 2) → L.card ≤ s.card) :
    ∃ M, Choices F M s G := by
  have apart : ∀ r ∈ s, ∀ b ∈ s, r ≠ b → Apart (G r) (G b) := by
    intro r r' b b' ne A p B q h
    have := (triple (u _ (v _ r' p)) (u _ (v _ b' q))).mp h
    have := d _ r' _ b' ne _ p _ q
    omega
  have take (i : ↥s) := z i i.property
  unfold Finset.Nonempty at take
  choose f h using take
  have inj : Function.Injective f := by
    intro i j e
    by_contra n
    exact apart _ i.property _ j.property (fun t => n (Subtype.ext t))
      _ (h i) _ (h j) (by rw [e];exact self_touch _)
  let M := univ.image f
  have size : M.card = s.card := by
    unfold M
    rw [card_image_of_injective _ inj,card_univ,Fintype.card_coe]
  refine ⟨M,⟨?_,?_,?_⟩,size,z,v,apart⟩
  · intro U x
    obtain ⟨i,_,rfl⟩ := mem_image.mp x
    exact v _ i.property (h i)
  · intro U x V y t
    obtain ⟨i,_,rfl⟩ := mem_image.mp x
    obtain ⟨j,_,rfl⟩ := mem_image.mp y
    by_contra n
    exact apart _ i.property _ j.property (fun e => n (congrArg f (Subtype.ext e))) _ (h i) _ (h j) t
  intro L sub pa
  rw [size]
  apply mx L sub
  intro A a B b ne
  by_contra! h
  exact ne (pa _ a _ b ((triple (u _ (sub a)) (u _ (sub b))).mpr h))

omit [DecidableEq ι] in
theorem few_singles (n : T.card = 4) (v : ∀ r ∈ s, ∀ P ∈ G r, P.card = 4)
    (few : (s.filter (fun r => (G r).card = 1 ∧ ∀ P ∈ G r, 3 ≤ (T ∩ P).card)).card ≤ 1) :
    AtMostOneSingle s G T := by
  have f (r) (k : r ∈ s) (U) (e : G r = {U}) (t : Touch T U) :
      r ∈ s.filter (fun r => (G r).card = 1 ∧ ∀ P ∈ G r, 3 ≤ (T ∩ P).card) := by
    refine mem_filter.mpr ⟨k,by rw [e,card_singleton],?_⟩
    intro P p
    have x := v r k P p
    rw [e,mem_singleton] at p
    subst P
    exact (triple n x).mp t
  intro r k b p ne U V e q t w
  exact ne (card_le_one.mp few _ (f r k U e t) _ (f b p V q w))

omit [DecidableEq ι] in
theorem both (n : T.card = 4) (v : ∀ r ∈ s, ∀ P ∈ G r, P.card = 4)
    (p : ∃ l ∈ s, (G l).card = 2 ∧ ∀ P ∈ G l, 3 ≤ (T ∩ P).card) :
    WholePair s G T := by
  obtain ⟨l,w,f,q⟩ := p
  obtain ⟨U,V,z,e⟩ := card_eq_two.mp f
  have u : U ∈ G l := by rw [e];simp
  have a : V ∈ G l := by rw [e];simp
  exact ⟨l,w,U,V,z,e,(triple n (v _ w _ u)).mpr (q U u),(triple n (v _ w _ a)).mpr (q V a)⟩

end Sauer.Products.Main
