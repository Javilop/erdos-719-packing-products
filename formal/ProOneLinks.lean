import ProOneBridge
import ProOneCones

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Products
variable {α : Type*} [LinearOrder α]
variable {F M : Family α} {r : ℕ}

/-- A finite record of the link reduction of Davis and contributors.
    The index is the face size. Only a maximum packing of the projected
    family is recorded at each branch, never a cover. Different leaves
    can use different product criteria. -/
inductive ProductLinks : ℕ → Family α → Prop
  | empty (r : ℕ) : ProductLinks r ∅
  | leaf {F : Family α} (test : ByProducts F) : ProductLinks 3 F
  | branch {F M : Family α} {r : ℕ} (v : α)
      (link : ProductLinks (r+3) (Small.Link v F))
      (optimum : MaximalSize (Small.Link v F) M)
      (rest : ProductLinks (r+4) (Small.Residue v F M)) :
      ProductLinks (r+4) F

theorem upgrade (p : Small.Paid r F) (h : MaximalSize F M) : Desired F M r := by
  obtain ⟨N,t,n,C,z,k,c⟩ := p
  exact ⟨C,z,k,c.trans (Nat.mul_le_mul_left r (h.2.2 _ t n))⟩

theorem ProductLinks.enough (p : ProductLinks r F) (u : Uniform (r+1) F) :
    Small.Paid r F := by
  induction p with
  | empty =>
    exact ⟨∅,Subset.rfl,by simp [Packed],∅,by simp [Uniform],by simp [Covers],by simp⟩
  | leaf h =>
    obtain ⟨N,C,n,z,v,c,q⟩ := together u h
    exact ⟨N,n,z,C,v,q,c⟩
  | @branch F M r v _ m _ link rest =>
    have d := upgrade (link (Small.at_link_size u)) m
    obtain ⟨N,n,a,q⟩ := rest (fun U h => u U (Small.at_residue.mp h).1)
    have inc : N ⊆ F := fun _ h => (Small.at_residue.mp (n h)).1
    exact Small.pack_glue (image_subset_iff.mpr fun X x => (Small.at_link.mp (m.1 x)).2)
      inc (Small.cone_apart m.1 n) (Small.cone_pack m.1 m.2.1) a
      (Small.cone_cover u m.1 d q)

/-- Section 10, including arbitrary finite link reductions. -/
theorem erdos_719_product_links :
    ∀ r : ℕ, 2 ≤ r → ∀ (n : ℕ) (H : Finset (Finset (Fin n))),
    ProductLinks r (simplices H r) →
    H.IsUniform r → ∃ D : Finset (Finset (Fin n)),
      H.IsCompleteHypergraphDecomposition r D ∧
        D.card ≤ Hypergraph.cliqueExtremalNumber n r (r + 1) := by
  intro r _ n H p u
  obtain ⟨M,sub,q,C,g,h,c⟩ := p.enough (fun _ z => (simplex.mp z).1)
  obtain ⟨D,d,x⟩ := partition_of_packing u sub q
  exact ⟨D,d,by have := after_cover u g h;omega⟩

end Sauer.Products
