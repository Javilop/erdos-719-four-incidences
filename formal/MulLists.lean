import MulChoice

set_option autoImplicit false
open Finset Sauer.Exchanges Sauer.Exchanges.Triples
noncomputable section
namespace Sauer.FourUse
variable {α : Type*} [DecidableEq α] {F M : Family α} {k : ℕ}
variable {U V T P Q A : Finset α} {x y z d e : α}


variable {s : Panel α} {p q : Slot α}

def roster (M F : Family α) (s : Panel α) (V : Finset α) : Family α :=
  (overlap F M).filter fun T => (s T).2.1 = V ∧ (s T).2 ∉ slots M F

theorem on_list : T ∈ roster M F s V ↔
    T ∈ overlap F M ∧ (s T).2.1 = V ∧ (s T).2 ∉ slots M F := mem_filter

theorem Selects.recipient (b : Selects M F s) (h : T ∈ roster M F s V) :
    V ∈ M ∧ 3 ≤ (marks M F V).card ∧
      ∃ d ∈ marks M F V, (s T).2.2 = {d} ∧ T ∈ entries F M V d := by
  obtain ⟨o,eq,n⟩ := on_list.mp h
  have r := (b T o).second.passive n
  rw [← eq]
  exact ⟨r.row,r.many,r.fixed⟩

theorem Selects.sender (b : Selects M F s) (h : T ∈ roster M F s V) :
    Supplied M F T (s T).1 ∧ (s T).1.1 ≠ V := by
  obtain ⟨o,eq,_⟩ := on_list.mp h
  rw [← eq]
  exact ⟨(b T o).first,(b T o).apart⟩

theorem Selects.beam (b : Selects M F s) (h : T ∈ roster M F s V)
    (hp : (s T).1 = p) : Supplied M F T p ∧ p.1 ≠ V :=
  hp ▸ b.sender h

theorem Selects.list_size (b : Selects M F s)
    (m : MaximalSize F M) (sz : Uniform k F) (bound : Bounded F M) (V : Finset α) :
    (roster M F s V).card ≤ (marks M F V).card := by
  by_cases hn : (roster M F s V).Nonempty
  · obtain ⟨t,tm⟩ := hn
    obtain ⟨u,n,d,_,_,_⟩ := b.recipient tm
    let chooseFace (T : Finset α) (h : T ∈ roster M F s V) :=
      Classical.choose (b.recipient h).2.2
    have ax (T : Finset α) (h : T ∈ roster M F s V) :
        chooseFace T h ∈ marks M F V ∧ T ∈ entries F M V (chooseFace T h) := by
      have g := Classical.choose_spec (b.recipient h).2.2
      exact ⟨g.1,g.2.2⟩
    let place (T : Finset α) := if h : T ∈ roster M F s V then chooseFace T h else d
    have ext (T : Finset α) (h : T ∈ roster M F s V) : place T = chooseFace T h := by
      simp only [place,dif_pos h]
    refine card_le_card_of_injOn place ?_ ?_
    · intro T h
      change T ∈ roster M F s V at h
      rw [ext T h]
      exact (ax T h).1
    intro P a Q c eq
    change P ∈ roster M F s V at a
    change Q ∈ roster M F s V at c
    rw [ext P a,ext Q c] at eq
    have z := (ax Q c).2
    rw [← eq] at z
    exact record_unique m sz bound u (ax P a).1 (by omega) (ax P a).2 z
  rw [not_nonempty_iff_eq_empty.mp hn,card_empty]
  exact Nat.zero_le _

theorem Selects.third (b : Selects M F s) (m : MaximalSize F M)
    (sz : Uniform k F) (bound : Bounded F M)
    (h : T ∈ roster M F s V) (w : P ∈ roster M F s V)
    (u : Q ∈ roster M F s V) (n : T ≠ P) (r : Q ≠ T) (l : Q ≠ P)
    (a : (s T).1 = p) (e : (s P).1 = p) (f : Light M F p) :
    (s Q).1.1 ≠ p.1 := by
  intro equ
  obtain ⟨hv,co,x,hx,_,tx⟩ := b.recipient h
  obtain ⟨_,_,y,hy,_,py⟩ := b.recipient w
  obtain ⟨_,_,z,hz,_,qz⟩ := b.recipient u
  obtain ⟨⟨hp,tp⟩,ne⟩ := b.beam h a
  obtain ⟨⟨_,pp⟩,_⟩ := b.beam w e
  have card := pair_slots m sz hp f hv ne tp tx (mark_sub hx) pp py (mark_sub hy) n
  obtain ⟨⟨hq,qq⟩,nq⟩ := b.sender u
  obtain ⟨d,hd,td⟩ := debit.mp qq
  obtain ⟨i,_,j,_,_⟩ := opposing m sz (row_live hq) hv nq td qz
    (tag_recovers hq hd).1 (mark_sub hz)
  have cut : z ∈ V \ p.1 := by rw [← equ,j];simp
  rw [card,mem_insert,mem_singleton] at cut
  rcases cut with rfl|rfl
  · exact r (record_unique m sz bound hv hz (by omega) qz tx)
  exact l (record_unique m sz bound hv hz (by omega) qz py)

end Sauer.FourUse
