import MulBest

set_option autoImplicit false
open Finset Sauer.Exchanges Sauer.Exchanges.Triples
noncomputable section
namespace Sauer.FourUse
variable {α : Type*} [DecidableEq α] {F M : Family α} {k : ℕ}
variable {U V T P Q A : Finset α} {x y z d e : α}


variable {p q r t l : Slot α}
variable {w : Loom α}
open Sauer.Anchors
variable {K J : Finset (Slot α)}

variable {w' : Loom α} {x₁ x₂ y₁ y₂ : Slot α}

def NewEdges (M F : Family α) (w w' : Loom α) (x₁ y₁ x₂ y₂ : Slot α) : Prop :=
  ∀ i j, Wire M F w' i j → Wire M F w i j ∨ duo x₁ y₁ i j ∨ duo x₂ y₂ i j

theorem NewEdges.crossed (e : NewEdges M F w w' x₁ y₁ x₂ y₂)
    (b : Sound M F w) (a : Bounds M F) (g : Full M F w K)
    (h₁ : x₁ ∈ K) (h₂ : x₂ ∈ K)
    (i : p ∈ K) (j : q ∈ slots M F) (o : q ∉ K) (v : Wire M F w' p q) :
    p = x₁ ∧ q = y₁ ∨ p = x₂ ∧ q = y₂ := by
  rcases e p q v with c|(c|⟨_,rfl⟩)|(c|⟨_,rfl⟩)
  · exact (o (g.closed (b.degree a) i j c)).elim
  · exact .inl c
  · exact (o h₁).elim
  · exact .inr c
  exact (o h₂).elim

theorem Best.swap (z : Best M F w) (g : Full M F w K)
    (b : Sound M F w) (a : Bounds M F)
    (b' : Sound M F w') (pK : p ∈ K) (qK : q ∈ K) (ne : p ≠ q)
    (lost : ¬ Wire M F w' p q) (e : NewEdges M F w w' x₁ y₁ x₂ y₂)
    (h₁ : x₁ ∈ K) (h₂ : x₂ ∈ K) (sep : y₁ = y₂ → x₁ = x₂) : False := by
  apply z.block g b'
  refine ⟨⟨p,pK,q,qK,ne,lost⟩,?_,?_,?_⟩
  · intro i _ ci j _ cj d
    rcases e i j d with c|(⟨rfl,_⟩|⟨_,rfl⟩)|(⟨rfl,_⟩|⟨_,rfl⟩)
    · exact c
    · exact (ci h₁).elim
    · exact (cj h₁).elim
    · exact (ci h₂).elim
    exact (cj h₂).elim
  · intro i hi
    have sub : neighbors (slots M F \ K) (Wire M F w') i ⊆ {y₁,y₂} := by
      intro j hj
      obtain ⟨u,d⟩ := mem_neighbors.mp hj
      obtain ⟨n,o⟩ := mem_sdiff.mp u
      rw [mem_insert,mem_singleton]
      exact Or.imp And.right And.right (e.crossed b a g h₁ h₂ hi n o d)
    exact (card_le_card sub).trans card_le_two
  · intro i hi out
    have v (j) (j0 : j ∈ neighbors K (Wire M F w') i) :
        j = x₁ ∧ i = y₁ ∨ j = x₂ ∧ i = y₂ := by
      obtain ⟨jK,d⟩ := mem_neighbors.mp j0
      exact e.crossed b a g h₁ h₂ jK hi out (d.reverse b')
    refine card_le_one.mpr ?_
    intro j hj k hk
    rcases v j hj with ⟨rfl,u⟩|⟨rfl,u⟩ <;> rcases v k hk with ⟨rfl,d⟩|⟨rfl,d⟩
    · rfl
    · exact sep (u.symm.trans d)
    · exact (sep (d.symm.trans u)).symm
    rfl

end Sauer.FourUse
