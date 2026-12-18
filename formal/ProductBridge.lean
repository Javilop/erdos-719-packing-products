import ProductTwo
import Decomposition

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Products
variable {α : Type*} [DecidableEq α]
variable {F M X Y C : Family α} {U V T P Q : Finset α}

/-- The hypothesis of Theorem 2, using the groups themselves as indices. -/
def TwoSingleProduct (F : Family α) :=
  ∃ (M : Family α) (s : Finset (Family α)), Choices F M s id ∧
    (∀ g ∈ s, g.card ≤ 2) ∧ (s.filter fun g => g.card = 1).card ≤ 2

def ByPieces (F : Family α) :=
  ∃ parts : Finset (Family α), parts.biUnion id = F ∧
    (∀ B ∈ parts, TwoSingleProduct B) ∧
    ∀ B ∈ parts, ∀ C ∈ parts, B ≠ C → Apart B C

theorem single_piece (u : Uniform 4 F) (q : TwoSingleProduct F) :
    ∃ (M C : Family α), M ⊆ F ∧ Packed M ∧ Uniform 3 C ∧
      C.card ≤ 3 * M.card ∧ Covers F C := by
  obtain ⟨M,s,h,t,a⟩ := q
  obtain ⟨C,z⟩ := h.atMostTwo u t a
  exact ⟨M,C,h.optimum.1,h.optimum.2.1,z⟩

theorem joined (u : Uniform 4 F) (q : ByPieces F) :
    ∃ (M C : Family α), M ⊆ F ∧ Packed M ∧ Uniform 3 C ∧
      C.card ≤ 3 * M.card ∧ Covers F C := by
  classical
  obtain ⟨parts,e,h,k⟩ := q
  have sub (B : Family α) (b : B ∈ parts) : B ⊆ F := by
    rw [← e]
    exact fun R r => mem_biUnion.mpr ⟨B,b,r⟩
  have ex (B : Family α) : ∃ (P C : Family α), B ∈ parts →
      P ⊆ B ∧ Packed P ∧ Uniform 3 C ∧ C.card ≤ 3 * P.card ∧ Covers B C := by
    by_cases b : B ∈ parts
    · obtain ⟨P,C,m⟩ := single_piece (fun T t => u _ (sub B b t)) (h B b)
      exact ⟨P,C,fun _ => m⟩
    exact ⟨∅,∅,fun x => (b x).elim⟩
  choose P C z using ex
  obtain ⟨m,p,c⟩ := many_rows (s := parts) (F := F) P
    (fun B b => (z B b).1.trans (sub B b))
    (fun B b => (z B b).2.1)
    (fun B b R a d T t W w => k B b R a d T ((z B b).1 t) W ((z R a).1 w))
  refine ⟨_,parts.biUnion C,m,p,?_,?_,?_⟩
  · intro T t
    obtain ⟨B,b,y⟩ := mem_biUnion.mp t
    exact (z B b).2.2.1 T y
  · rw [c,mul_sum]
    exact card_biUnion_le.trans (sum_le_sum fun B b => (z B b).2.2.2.1)
  · intro T t
    rw [← e] at t
    obtain ⟨B,b,y⟩ := mem_biUnion.mp t
    obtain ⟨W,w,inc⟩ := (z B b).2.2.2.2 T y
    exact ⟨_,mem_biUnion.mpr ⟨B,b,w⟩,inc⟩

/-- The rank-three decomposition consequence, allowing independent
components with separate products. -/
theorem erdos_719_products :
    ∀ (n : ℕ) (H : Finset (Finset (Fin n))), ByPieces (simplices H 3) →
    H.IsUniform 3 → ∃ D : Finset (Finset (Fin n)),
      H.IsCompleteHypergraphDecomposition 3 D ∧
        D.card ≤ Hypergraph.cliqueExtremalNumber n 3 (3 + 1) := by
  intro n H q h
  obtain ⟨M,C,sub,p,uc,c,hit⟩ := joined (fun U t => (simplex.mp t).1) q
  obtain ⟨D,d,x⟩ := partition_of_packing h sub p
  exact ⟨D,d,by have := after_cover h uc hit; omega⟩

end Sauer.Products
