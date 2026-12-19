import ProOneRedeem

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Products.Main
variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]
variable {F M C L X Y : Family α} {s D J Z R : Finset ι} {G : ι → Family α}
variable {U V T P Q A B E H O W U' H' T' : Finset α}
variable {r b l g m n : ι}
variable {i j k v z a x y w t h u f p q d c o j' i' x' y' : α}

/-- A member touches both options of one paired group. -/
def WholePair (s : Finset ι) (G : ι → Family α) (T : Finset α) : Prop :=
  ∃ l ∈ s, ∃ P Q, P ≠ Q ∧ G l = {P,Q} ∧ Touch T P ∧ Touch T Q

/-- Two distinct singleton positions cannot both be hit. -/
def AtMostOneSingle (s : Finset ι) (G : ι → Family α) (T : Finset α) : Prop :=
  ∀ r ∈ s, ∀ b ∈ s, r ≠ b → ∀ U V, G r = {U} → G b = {V} → Touch T U → ¬ Touch T V

omit [DecidableEq ι] in
theorem WholePair.charge (h : WholePair s G T) (all : ∀ l ∈ pairs s G, Honour G C l) :
    Paid C T := by
  obtain ⟨l,u,P,Q,n,e,p,q⟩ := h
  have b : l ∈ pairs s G := mem_filter.mpr ⟨u,by rw [e,card_pair n]⟩
  apply all l b T
  intro V m
  rw [e,mem_insert,mem_singleton] at m
  rcases m with rfl|rfl <;> assumption

omit [DecidableEq ι] in
theorem Scene.regular (d : Scene F M s G) (v : l ∈ s) (out : l ∉ pairs s G) :
    Sole F M s G l (row G l) := by
  have b : (G l).card ≠ 2 := fun e => out (mem_filter.mpr ⟨v,e⟩)
  have := d.two l v
  have := card_pos.mpr (d.nonempty l v)
  obtain ⟨U,e⟩ := card_eq_one.mp (show (G l).card = 1 by omega)
  have a : Sole F M s G l U := ⟨d,v,e⟩
  rw [a.ident]
  exact a

omit [DecidableEq ι] in
theorem Scene.single_contact (d : Scene F M s G) (n : ¬ WholePair s G T)
    (u : l ∈ s) (z : ∀ P ∈ G l, Touch T P) :
    l ∉ pairs s G ∧ G l = {row G l} ∧ Touch T (row G l) := by
  have h : l ∉ pairs s G := by
    intro w
    obtain ⟨P,Q,k,e⟩ := card_eq_two.mp (mem_filter.mp w).2
    exact n ⟨l,u,P,Q,k,e,z _ (by rw [e];simp),z _ (by rw [e];simp)⟩
  have a := d.regular u h
  exact ⟨h,a.single,z _ a.atG⟩

theorem Scene.unique_contact (d : Scene F M s G) (k : T ∈ F) (n : ¬ WholePair s G T)
    (h : AtMostOneSingle s G T) :
    ∃ r ∈ s \ pairs s G, Local s G r T ∧ Touch (row G r) T := by
  obtain ⟨r,j,v⟩ := d.hit k
  obtain ⟨o,q,t⟩ := d.single_contact n j v
  refine ⟨r,mem_sdiff.mpr ⟨j,o⟩,?_,t.symm⟩
  intro b g ne
  by_contra! p
  obtain ⟨_,u,f⟩ := d.single_contact n g p
  exact h r j b g ne.symm _ _ q u t f

end Sauer.Products.Main
