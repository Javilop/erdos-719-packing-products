import ProductChoices

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Products
variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]
variable {F M X Y C : Family α} {U V T P Q : Finset α} {s : Finset ι}

variable {G : ι → Family α} {i j : ι}

/-- A member that fails to hit every option at every other position. -/
def Local (s : Finset ι) (G : ι → Family α) (i : ι) (T : Finset α) :=
  ∀ j ∈ s, j ≠ i → ∃ U ∈ G j, ¬ Touch T U

omit [DecidableEq ι] in
lemma Local.at_single (l : Local s G i T) (j' : j ∈ s) (ne : j ≠ i)
    (one : G j = {U}) : ¬ Touch T U := by
  obtain ⟨V,hv,out⟩ := l j j' ne
  rw [one] at hv
  rwa [← mem_singleton.mp hv]

/-- Two mutually avoiding local members necessarily witness opposite
endpoints at another position. This also allows more than two options. -/
lemma Choices.witness (h : Choices F M s G) (t : T ∈ F) (u : U ∈ F) (a : ¬ Touch T U)
    (lt : Local s G i T) (lu : Local s G i U) :
    ∃ j ∈ s, j ≠ i ∧ ∃ P ∈ G j, ∃ Q ∈ G j,
      P ≠ Q ∧ Touch T P ∧ ¬ Touch T Q ∧ Touch U Q ∧ ¬ Touch U P := by
  have ne : T ≠ U := fun e => a (e ▸ self_touch T)
  have sub : ({T,U} : Family α) ⊆ F :=
    insert_subset t (singleton_subset_iff.mpr u)
  have pa : Packed ({T,U} : Family α) :=
    Packed.add (by simp [Packed]) (by simpa using (show ¬ Touch U T from fun z => a z.symm))
  obtain ⟨j,hj,hji,b⟩ := h.more sub pa {i} (by simp [ne])
  have ji : j ≠ i := by simpa using hji
  obtain ⟨P,hp,up⟩ := lu j hj ji
  obtain ⟨Q,hq,tq⟩ := lt j hj ji
  have dis : ∀ V ∈ G j, Touch T V ∨ Touch U V := by
    intro V hv
    obtain ⟨W,hw,o⟩ := b V hv
    rcases mem_insert.mp hw with rfl | m
    · exact Or.inl o.symm
    · rw [mem_singleton.mp m] at o
      exact Or.inr o.symm
  have tp := (dis _ hp).resolve_right up
  have uq := (dis _ hq).resolve_left tq
  exact ⟨j,hj,ji,P,hp,Q,hq,fun e => tq (e ▸ tp),tp,tq,uq,up⟩

omit [DecidableEq ι] in
lemma Local.both_excluded (l : Local s G i T) (j' : j ∈ s) (ne : j ≠ i)
    (two : G j = {P,Q}) (p : Touch T P) : ¬ Touch T Q := by
  obtain ⟨V,hv,o⟩ := l j j' ne
  rw [two] at hv
  rcases mem_insert.mp hv with rfl | m
  · exact (o p).elim
  · rwa [← mem_singleton.mp m]

end Sauer.Products
