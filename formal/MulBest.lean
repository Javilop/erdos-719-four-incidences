import MulDegree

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

def Best (M F : Family α) (w : Loom α) : Prop :=
  ∀ w' : Loom α, Sound M F w' →
    (cliques (slots M F) (Wire M F w)).card ≤ (cliques (slots M F) (Wire M F w')).card

theorem Bounds.best (a : Bounds M F) : ∃ w, Sound M F w ∧ Best M F w := by
  classical
  let L : ℕ → Prop := fun n => ∃ w, Sound M F w ∧
    (cliques (slots M F) (Wire M F w)).card = n
  have E : ∃ n, L n := by
    obtain ⟨w,z⟩ := loom_exists a.maximum a.uniform a.bound
    exact ⟨_,w,z,rfl⟩
  obtain ⟨w,b,eq⟩ := Nat.find_spec E
  refine ⟨w,b,?_⟩
  intro w' b'
  rw [eq]
  exact Nat.find_min' E ⟨w',b',rfl⟩

theorem Best.block (o : Best M F w) (g : Full M F w K)
    {w' : Loom α} (b' : Sound M F w') (moved : Redirect (slots M F)
      (Wire M F w) (Wire M F w') K) : False :=
  (not_lt_of_ge (o w' b')) (card_lt_card (moved.shrink g))

theorem Full.tied (g : Full M F w K) (b : Sound M F w) (a : Bounds M F)
    (i : p ∈ K) (h : T ∈ budget M F p) :
    ∃ q ∈ K, Normal M F w T p q ∨ ∃ V P, Trail w V T P p q := by
  obtain ⟨q,j,e,_⟩ := g.outlet b a i (budget_tokens h)
  obtain ⟨d,_,o⟩ := debit.mp h
  exact ⟨q,j,Or.resolve_left e (fun f => (mem_overlap.mp (entry.mp o).1).2.1 f.1.1)⟩

theorem Full.spent (g : Full M F w K) (b : Sound M F w) (a : Bounds M F)
    (i : p ∈ K) (h : T ∈ budget M F p) :
    p = (w.s T).1 ∨ p = (w.s T).2 := by
  obtain ⟨q,_,e|⟨V,P,f⟩⟩ := g.tied b a i h
  · rcases e.2.2 with z|z
    · exact .inl z.1
    exact .inr z.1
  exact .inl f.2.1

theorem Full.paired (g : Full M F w K) (b : Sound M F w) (a : Bounds M F)
    (i : send w.s T ∈ K) (h : T ∈ page M F w.s V) :
    ∃ P, w.r V T P ∧ send w.s P ∈ K := by
  have z := (b.panel.sender (on_page.mp h).2).1
  obtain ⟨q,j,e|⟨U,P,f⟩⟩ := g.tied b a i z.2
  · exact (page_out h e.2.1).elim
  have t := (page_at (trail_page b f).1).symm.trans (page_at h)
  subst U
  exact ⟨P,f.1,f.2.2 ▸ j⟩

theorem Full.clan_edge (g : Full M F w K) (b : Sound M F w) (a : Bounds M F)
    (i : p ∈ K) (h : Clan M F p.1) :
    ∃ q ∈ K, Home M F w p.1 p q := by
  have t : p.1 ∈ tokens M F p := by
    rw [tokens,if_pos h.2]
    exact mem_insert_self _ _
  obtain ⟨q,j,e|e|⟨V,P,e⟩,_⟩ := g.outlet b a i t
  · exact ⟨q,j,e⟩
  · exact ((mem_overlap.mp e.1).2.1 h.1).elim
  exact ((mem_overlap.mp (page_overlap (trail_page b e).1)).2.1 h.1).elim

end Sauer.FourUse
