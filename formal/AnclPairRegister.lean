import AnclAnyPayment

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Anchors
open Sauer.Exchanges Sauer.Exchanges.Triples Sauer.Products Sauer.FourUse
open scoped Classical
variable {α : Type*} [DecidableEq α]
variable {M F X Y K L C : Family α} {U T N D P H A B W S : Finset α}
variable {d e a b y z : α} {p q : Slot α} {s : Panel α} {c c' : Fin 3}
variable {V Q J : Finset (Slot α)} {Adj : Slot α → Slot α → Prop}
variable {links : Finset (Slot α) → Family α}
variable {allowed : Finset (Slot α) → Finset α → Slot α → Slot α → Prop}
variable {O : Fin 3 → Finset (Slot α)} {guardRows : Family α} {buy : Fin 3 → Family α}
variable {f : Finset α → Fin 3 → Finset α} {u : Finset α → Fin 3 → Family α}
variable {G E : Finset α} {l n : Slot α} {w : Loom α} {k : ℕ}
theorem intact {ι : Type*} [DecidableEq ι] (A : Finset ι) (x y : ι)
    (n : x ∈ A → y ∈ A → False) : (A ∩ {x,y}).card ≤ 1 := by
  apply card_le_one.mpr
  intro i g j h
  simp only [mem_inter,mem_insert,mem_singleton] at g h
  grind

theorem remained {ι γ : Type*} [DecidableEq ι] {R A : Finset ι} {ρ : ι → ι → Prop}
    {g : ι → γ} (r : Weave R g ρ) (sub : A ⊆ R)
    (h : ∀ i j, ρ i j → i ∈ A → j ∈ A → False) : A.card ≤ 2 := by
  cases r with
  | small l => exact (card_le_card sub).trans l
  | three a b c e =>
    have u := intact A a b (h _ _ (.inl ⟨rfl,rfl⟩))
    have v : A ⊆ insert c (A ∩ {a,b}) := by
      intro i j
      have l := sub j
      rw [e] at l
      simp only [mem_insert,mem_inter,mem_singleton] at *
      grind
    exact (card_le_card v).trans ((card_insert_le _ _).trans (by omega))
  | four a b c d e =>
    have u := intact A a b (h _ _ (.inl (.inl ⟨rfl,rfl⟩)))
    have v := intact A c d (h _ _ (.inr (.inl ⟨rfl,rfl⟩)))
    have k : A ⊆ (A ∩ {a,b}) ∪ (A ∩ {c,d}) := by
      intro i j
      have l := sub j
      rw [e] at l
      simp only [mem_insert,mem_inter,mem_singleton,mem_union] at *
      grind
    exact (card_le_card k).trans ((card_union_le _ _).trans (by omega))

theorem four_safe (b : Sound M F w) (m : MaximalSize F M) (sz : Uniform 4 F) (bound : Bounded F M)
    (t : Strategy M F (slots M F) (Wire M F w) atRow faceOf (listed M F w)
    (access M F w) (locks M F) O buy guardRows) (e : (marks M F U).card = 4) (c : Fin 3) :
    (banned M F w.s O buy U c).card ≤ 2 := by
  exact remained (b.routes U) (fun _ i => on_page.mpr ⟨e,(mem_banned.mp i).1⟩)
    (fun _ _ a i j => trail_clear b m sz bound t a i j)

end Sauer.Anchors
