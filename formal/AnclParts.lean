import AnclSimple

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Anchors
open Sauer.Products Sauer.FourUse
variable {α : Type*} [DecidableEq α] {F M : Family α} {w : Loom α}
theorem after_classification (a : Bounds M F) (b : Sound M F w)
    (r : ∀ Q, Full M F w Q →
      Direct M F atRow faceOf Q ∨ ∃ p U T P, Auxiliary M F atRow faceOf Q p U T P) : Desired F M 3 :=
  classified_cover b a.maximum a.uniform a.bound r

/-- A component partition, or any partition into mutually avoiding
subfamilies. The maximum packing is chosen separately in each part. -/
def ByParts (F : Family α) :=
  ∃ parts : Finset (Family α), parts.biUnion id = F ∧
    (∀ G ∈ parts, ∃ M, MaximalSize G M ∧ Bounded G M) ∧
    ∀ G ∈ parts, ∀ H ∈ parts, G ≠ H → Apart G H

theorem ByParts.aggregate (p : ByParts F) (sz : Uniform 4 F)
    (test : ∀ M F : Family α, Bounds M F → Desired F M 3) :
    ∃ M ⊆ F, Packed M ∧ Desired F M 3 := by
  obtain ⟨parts,e,h,k⟩ := p
  have sub (G : Family α) (g : G ∈ parts) : G ⊆ F := by
    rw [← e]
    exact fun _ r => mem_biUnion.mpr ⟨G,g,r⟩
  have pick (G) (g : G ∈ parts) : ∃ P L : Family α,
      P ⊆ G ∧ Packed P ∧ Uniform 3 L ∧ Covers G L ∧ L.card ≤ 3 * P.card := by
    obtain ⟨P,m,b⟩ := h G g
    obtain ⟨L,u,v,z⟩ := test P G ⟨m,fun _ i => sz _ (sub G g i),b⟩
    exact ⟨P,L,m.1,m.2.1,u,v,z⟩
  choose! P L i t u v z using pick
  obtain ⟨m,r,c⟩ := many_rows (s := parts) (F := F) P
    (fun G g => (i G g).trans (sub G g)) t
    (fun G g H a d T j W x => k G g H a d T (i G g j) W (i H a x))
  refine ⟨_,m,r,parts.biUnion L,?_,?_,?_⟩
  · intro T j
    obtain ⟨G,g,y⟩ := mem_biUnion.mp j
    exact u G g T y
  · intro T j
    rw [← e] at j
    obtain ⟨G,g,y⟩ := mem_biUnion.mp j
    obtain ⟨W,a,l⟩ := v G g T y
    exact ⟨_,mem_biUnion.mpr ⟨G,g,a⟩,l⟩
  rw [c,mul_sum]
  exact card_biUnion_le.trans (sum_le_sum z)

/-- The Section 20 implication, parameterized by the cover theorem
so that the numerical hypothesis on the triple system is literal. -/
theorem erdos_719_of_local (n : ℕ) (H : Family (Fin n))
    (p : ByParts (simplices H 3)) (h : H.IsUniform 3)
    (test : ∀ M F : Family (Fin n), Bounds M F → Desired F M 3) :
    ∃ D : Family (Fin n), H.IsCompleteHypergraphDecomposition 3 D ∧
      D.card ≤ Hypergraph.cliqueExtremalNumber n 3 (3 + 1) := by
  obtain ⟨M,sub,x,C,u,hit,z⟩ := p.aggregate (fun _ i => (simplex.mp i).1) test
  obtain ⟨D,d,l⟩ := partition_of_packing h sub x
  exact ⟨D,d,by have := after_cover h u hit;omega⟩

end Sauer.Anchors
