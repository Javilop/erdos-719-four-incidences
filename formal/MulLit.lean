import MulHead
import AnclShape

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

theorem Full.lit (g : Full M F w K) (z : Best M F w)
    (b : Sound M F w) (a : Bounds M F) (i : p ∈ K) : Light M F p := by
  have n : (marks M F p.1).card ≠ 2 := by
    intro eq
    obtain ⟨q,j,e⟩ := g.clan_edge b a i ⟨row_live (g.1 i),eq⟩
    exact g.no_home z b a i j e
  have f := g.filled b a i
  have r := congrArg Finset.card f
  rw [card_image_of_injOn (b.inject p),g.neighbors_exact (b.degree a) i,
    card_erase_of_mem i,g.2.1,tokens,if_neg n] at r
  rcases capacity a.maximum a.uniform a.bound (g.1 i) with h|h
  · omega
  exact h.1

theorem Full.positions (g : Full M F w K) (z : Best M F w)
    (b : Sound M F w) (a : Bounds M F)
    (inj : Set.InjOn (atRow (α := α)) (K : Set (Slot α))) : Positions M F atRow faceOf K := by
  refine ⟨g.2.1,fun _ i => row_live (g.1 i),fun _ i => (g.lit z b a i).1,?_,inj⟩
  intro p h
  obtain ⟨d,x,y,r,_⟩ := exactly_free (g.lit z b a h)
  exact ⟨d,x,y,r⟩

theorem Full.holds (g : Full M F w K) (z : Best M F w)
    (b : Sound M F w) (a : Bounds M F) (i : p ∈ K)
    (e : T ∈ budget M F p) : faceOf p ⊆ T := by
  obtain ⟨d,_,_,r,c⟩ := exactly_free (g.lit z b a i)
  rw [r]
  rw [c] at e
  exact (entry.mp e).2

def replaceRoute (w : Loom α) (V : Finset α)
    (ρ : Finset α → Finset α → Prop) : Loom α :=
  { w with r := fun U => if U = V then ρ else w.r U }

variable {ρ : Finset α → Finset α → Prop}

theorem Sound.new_route (b : Sound M F w)
    (e : Weave (page M F w.s V) (send w.s) ρ) :
    Sound M F (replaceRoute w V ρ) := by
  refine ⟨b.panel,b.heads,?_⟩
  intro U
  by_cases t : U = V
  · subst U
    simpa only [replaceRoute,if_true] using e
  simpa only [replaceRoute,if_neg t] using b.routes U

theorem after_route (b : Sound M F w) (h : Tie M F (replaceRoute w V ρ) T p q) :
    (Tie M F w T p q ∧ T ∉ page M F w.s V) ∨ ∃ P, ρ T P ∧ p = send w.s T ∧ q = send w.s P := by
  rcases h with g|g|⟨U,P,f,hp,hq⟩
  · exact .inl ⟨.inl g,fun e => (mem_overlap.mp (page_overlap e)).2.1 g.1.1⟩
  · exact .inl ⟨.inr (.inl g),fun e => page_out e g.2.1⟩
  by_cases t : U = V
  · subst U
    exact .inr ⟨P,by simpa only [replaceRoute,if_true] using f,hp,hq⟩
  have k : w.r U T P := by simpa only [replaceRoute,if_neg t] using f
  exact .inl ⟨.inr (.inr ⟨U,P,k,hp,hq⟩),
    fun e => t ((page_at ((b.routes U).left k)).symm.trans (page_at e))⟩

end Sauer.FourUse
