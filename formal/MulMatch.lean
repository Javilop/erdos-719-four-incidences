import MulSheet
import MulWeave

set_option autoImplicit false
open Finset Sauer.Exchanges Sauer.Exchanges.Triples
noncomputable section
namespace Sauer.FourUse
variable {α : Type*} [DecidableEq α] {F M : Family α} {k : ℕ}
variable {U V T P Q A : Finset α} {x y z d e : α}


variable {ι β : Type*} [DecidableEq ι] {R : Finset ι}
variable {g : ι → β} {a b c d i j l : ι} {ρ : ι → ι → Prop}

theorem match_three (f : Few R g) (e : R = {a,b,c})
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) : ∃ ρ, Weave R g ρ := by
  by_cases y : g a = g b
  · have x := f a (by simp [e]) b (by simp [e]) c (by simp [e]) ab ac bc y
    have eq : R = {a,c,b} := by rw [e]; ext; simp [or_comm]
    exact ⟨_, .three a c b eq ac ab bc.symm x⟩
  exact ⟨_, .three a b c e ab ac bc y⟩

theorem match_equal (f : Few R g) (e : R = {a,b,c,d})
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
    (y : g a = g b) : ∃ ρ, Weave R g ρ := by
  have x := f a (by simp [e]) b (by simp [e]) c (by simp [e]) ab ac bc y
  have z := f b (by simp [e]) a (by simp [e]) d (by simp [e]) ab.symm bd ad y.symm
  have eq : R = {a,c,b,d} := by rw [e]; ext; simp [or_left_comm]
  exact ⟨_, .four a c b d eq ac ab ad bc.symm cd bd x z⟩

theorem match_four (f : Few R g) (e : R = {a,b,c,d})
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) : ∃ ρ, Weave R g ρ := by
  by_cases y : g a = g b
  · exact match_equal f e ab ac ad bc bd cd y
  by_cases z : g c = g d
  · have eq : R = {c,d,a,b} := by rw [e];ext;simp [or_comm,or_left_comm]
    exact match_equal f eq cd ac.symm bc.symm ad.symm bd.symm ab z
  exact ⟨_, .four a b c d e ab ac ad bc bd cd y z⟩

theorem match_exists (f : Few R g) (le : R.card ≤ 4) : ∃ ρ, Weave R g ρ := by
  by_cases l : R.card ≤ 2
  · exact ⟨_, .small l⟩
  by_cases t : R.card = 3
  · obtain ⟨a,b,c,ab,ac,bc,e⟩ := card_eq_three.mp t
    exact match_three f e ab ac bc
  obtain ⟨a,b,c,d,ab,ac,ad,bc,bd,cd,e⟩ := card_eq_four.mp (show R.card = 4 by omega)
  exact match_four f e ab ac ad bc bd cd

variable {s : Panel α}

def send (s : Panel α) (T : Finset α) : Slot α := (s T).1

theorem choose_weave (hs : Selects M F s) (m : MaximalSize F M)
    (sz : Uniform k F) (bound : Bounded F M) (V : Finset α) :
    ∃ ρ, Weave (page M F s V) (send s) ρ := by
  apply match_exists _ (page_size hs m sz bound V)
  intro x a y b z c xy xz yz e f
  exact hs.no_triple m sz bound (on_page.mp a).2 (on_page.mp b).2
    (on_page.mp c).2 xy xz.symm yz.symm e (Eq.symm f)

end Sauer.FourUse
