import ProductEnds

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Products
variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]
variable {F M X Y C : Family α} {U V T P Q : Finset α} {s : Finset ι}

/-- Each position supplies one member of F, chosen from a nonempty
family. No limit on the number of options is needed here. -/
structure Choices (F M : Family α) (s : Finset ι) (G : ι → Family α) : Prop where
  optimum : MaximalSize F M
  size : M.card = s.card
  nonempty : ∀ i ∈ s, (G i).Nonempty
  valid : ∀ i ∈ s, G i ⊆ F
  separate : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Apart (G i) (G j)

variable {G : ι → Family α} {i j : ι}

def singles (G : ι → Family α) (i : ι) : Finset (Family α) :=
  (G i).image fun t => {t}

omit [DecidableEq ι] in
lemma Choices.regions (h : Choices F M s G) :
    Regions F M s (singles G) (fun _ => 1) := by
  refine ⟨h.optimum,by simp [h.size],?_,?_,?_⟩
  · intro j hj
    exact (h.nonempty j hj).image _
  · intro j hj E he
    obtain ⟨T,ht,rfl⟩ := mem_image.mp he
    exact ⟨singleton_subset_iff.mpr (h.valid j hj ht),by simp [Packed],card_singleton _⟩
  · intro k hk l hl ne E he B hb
    obtain ⟨U,hu,rfl⟩ := mem_image.mp he
    obtain ⟨V,hv,rfl⟩ := mem_image.mp hb
    intro T ht R hr
    rw [mem_singleton.mp ht,mem_singleton.mp hr]
    exact h.separate k hk l hl ne _ hu _ hv

omit [DecidableEq ι] in
lemma whole_iff : Blocks T (singles G i) ↔ ∀ U ∈ G i, Touch T U := by
  constructor
  · intro h U hu
    obtain ⟨V,hv,p⟩ := h _ (mem_image.mpr ⟨_,hu,rfl⟩)
    rwa [mem_singleton.mp hv] at p
  · intro h E he
    obtain ⟨U,hu,rfl⟩ := mem_image.mp he
    exact ⟨U,mem_singleton_self _,h _ hu⟩

lemma Choices.hit (h : Choices F M s G) (t : T ∈ F) :
    ∃ i ∈ s, ∀ U ∈ G i, Touch T U := by
  obtain ⟨j,hj,b⟩ := h.regions.hit t
  exact ⟨j,hj,whole_iff.mp b⟩

/-- All options at some additional position must be blocked if the
incoming packing has more members than the singled-out positions. -/
theorem Choices.more (h : Choices F M s G) (x : X ⊆ F) (xp : Packed X)
    (I : Finset ι) (sm : I.card < X.card) :
    ∃ j ∈ s, j ∉ I ∧ ∀ U ∈ G j, ∃ V ∈ X, Touch U V := by
  classical
  by_contra! no
  have b := h.regions.cost x xp (fun j => if j ∈ I then 1 else 0) (by
    intro j hj
    by_cases q : j ∈ I
    · obtain ⟨U,hu⟩ := h.nonempty j hj
      exact ⟨{U},mem_image.mpr ⟨_,hu,rfl⟩,∅,empty_subset _,by simp [Apart],by simp [q]⟩
    · obtain ⟨U,hu,o⟩ := no j hj q
      refine ⟨{U},mem_image.mpr ⟨_,hu,rfl⟩,{U},Subset.rfl,?_,by simp⟩
      intro W hw T ht
      rw [mem_singleton.mp hw]
      exact o _ ht)
  rw [← sum_filter] at b
  simp only [sum_const, smul_eq_mul, mul_one] at b
  have z : (s.filter fun j => j ∈ I) ⊆ I := fun _ h' => (mem_filter.mp h').2
  exact sm.not_ge (b.trans (card_le_card z))

/-- The factor three for a maximum product with a genuine pair
available at every position, allowing more than two options. -/
theorem Choices.allPairs (h : Choices F M s G) (sz : Uniform 4 F)
    (multi : ∀ i ∈ s, 1 < (G i).card) :
    ∃ L : Family α, Uniform 3 L ∧ L.card ≤ 3 * M.card ∧ Covers F L := by
  apply h.regions.pay
  intro i hi
  obtain ⟨P,p,Q,q,ne⟩ := one_lt_card.mp (multi i hi)
  have hq : Touch P Q := by
    by_contra a
    have sub : ({P,Q} : Family α) ⊆ F :=
      insert_subset (h.valid i hi p) (singleton_subset_iff.mpr (h.valid i hi q))
    have pack : Packed ({P,Q} : Family α) :=
      Packed.add (by simp [Packed]) (by simpa using (show ¬ Touch Q P from fun z => a z.symm))
    obtain ⟨j,hj,ji,hit⟩ := h.more sub pack {i} (by simp [ne])
    obtain ⟨U,u⟩ := h.nonempty j hj
    obtain ⟨V,v,t⟩ := hit U u
    have v' : V ∈ G i := (show ({P,Q} : Family α) ⊆ G i from
      insert_subset p (singleton_subset_iff.mpr q)) v
    exact h.separate j hj i hi (by simpa using ji) _ u _ v' t
  obtain ⟨D,d,c,ok⟩ := ends_payment (sz _ (h.valid _ hi p)) (sz _ (h.valid _ hi q)) ne hq
  exact ⟨D,d,by simpa using c,fun T _ b => ok T (whole_iff.mp b _ p) (whole_iff.mp b _ q)⟩

end Sauer.Products
