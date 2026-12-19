import AnclOrigin
import AnclBorderEnd

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Anchors
open Sauer.Exchanges Sauer.Exchanges.Triples
variable {α β : Type*} [DecidableEq α]
variable {M F : Family α} {U T N D P H A B C : Finset α}
variable {row face : β → Finset α} {V Q : Finset β} {x y : β}
variable {G O W R K Y Z L : Finset α} {a b c d e f g s t u v w : α}
variable {I : Finset α} {i j k l x y z : α} {tail : α → α} {wing : α → Finset α}
variable {p b' t' : α}
variable {step pigment : α → α}
open Sauer.Products

variable {B' I' : Finset α} {e' d' x' : α} {tail' step' pigment' : α → α}
variable {wing' : α → Finset α}
variable {S S' : Finset α}
variable {h h' u' : α}
variable {X X' : Family α}
variable {J : Finset α} {v' s' : α}
variable {Y₀ Y₁ : Family α} {a' w' : α}
/-- The companion data at a marked position W. X contains the
source connectors, Y the current component's connectors. -/
structure Companion (M F : Family α) (W U B : Finset α) (a x h u w : α)
    (X Y : Family α) : Prop extends Arm M F W B a x h u where
  privateAt : ∃ P, Private M F W P ∧ Owner W P a x ∧ ∀ T, Private M F W T → T = P
  onArm : bar B a h ∈ Y
  onBridge : bar B a w ∈ Y
  source : ∃ I e d tail wing, Along M F U B I e d tail wing x W a w ∧
    ∀ i ∈ I, bar B e i ∈ X

theorem Companion.no_free (p : Companion M F W U B a x h u w X X') (q : FreeArms M F W Y₀ b y)
    (o : Owner W P b y) (l : Private M F W P)
    (m : MaximalSize F M) (sz : Uniform 4 F) (z : Apart Y₀ X') : False := by
  obtain ⟨G,_,s,g⟩ := p.privateAt
  rw [g P l] at o
  obtain ⟨rfl,rfl⟩ := same_private s o
  exact q.no_arm m sz z p.toArm p.onArm

theorem Companion.no_shared (p : Companion M F W U B a x h u w X X')
    (q : Companion M F W T A b y h' u' w' Y₀ Y₁)
    (m : MaximalSize F M) (sz : Uniform 4 F) (z : Apart X' Y₁) (g : Apart X Y₁) : False := by
  obtain ⟨P,_,o,k⟩ := p.privateAt
  obtain ⟨H,t,f,_⟩ := q.privateAt
  rw [k H t] at f
  obtain ⟨rfl,rfl⟩ := same_private o f
  obtain ⟨_,_,_,_,_,s,i⟩ := p.source
  exact s.disjoint q.toArm m sz (z _ p.onBridge _ q.onArm)
    (fun _ v => g _ (i _ v) _ q.onArm)

theorem Companion.shown (p : Companion M F W U B a x h u w X X') (l : Private M F W H) :
    insert x B ⊆ H := by
  obtain ⟨P,_,o,k⟩ := p.privateAt
  rw [k H l]
  refine insert_subset o.fresh ?_
  intro b g
  exact o.mem.mpr (.inr ⟨fun z => p.gap (z ▸ g),p.core g⟩)

end Sauer.Anchors
