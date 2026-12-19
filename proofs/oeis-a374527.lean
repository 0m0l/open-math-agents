import OMAStatements.S_oeis_a374527
import Mathlib

/- Ralf Stephan's A374527, first proved in PR #46394. The residue argument below
also bounds the exceptional integers for adjoining a term to ALL powers of two. -/
open OMA.S_oeis_a374527 Finset
namespace DyadicSidon

def powers : Set ℕ := Set.range (fun i : ℕ => 2^i)

private theorem separated : IsSidonSet powers := by
  have gap {a b : ℕ} (ha : a ∈ powers) (hb : b ∈ powers) (h : a < b) : a+a ≤ b := by
    obtain ⟨i,rfl⟩ := ha
    obtain ⟨j,rfl⟩ := hb
    have hij : i < j := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h
    simpa [pow_succ, Nat.mul_two] using Nat.pow_le_pow_right (by decide : 0 < 2) hij
  have top {a b c d : ℕ} (ha : a ∈ powers) (hb : b ∈ powers) (hc : c ∈ powers)
      (hd : d ∈ powers) (h : a+b = c+d) : c ≤ max a b := by
    obtain ⟨i,hi⟩ := hd
    have : 0 < d := hi ▸ Nat.two_pow_pos i
    by_contra! lt
    have := gap ha hc (lt_of_le_of_lt (le_max_left ..) lt)
    have := gap hb hc (lt_of_le_of_lt (le_max_right ..) lt)
    omega
  intro a ha b hb c hc d hd h
  have := top ha hb hc hd h
  have := top ha hb hd hc (by omega)
  have := top hc hd ha hb h.symm
  have := top hc hd hb ha (by omega)
  omega

private abbrev I (m : ℕ) := Fin (m+1)
private def code (m : ℕ) (i : I m) := (2 : ZMod (2^m))^i.val

private lemma repr {x : ℕ} (hx : x ∈ powers) (m : ℕ) : ∃ i, (x : ZMod (2^m)) = code m i := by
  obtain ⟨j,rfl⟩ := hx
  push_cast
  by_cases h : j ≤ m
  · exact ⟨⟨j, by omega⟩, rfl⟩
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (show m ≤ j by omega)
  have hz : (2 : ZMod (2^m))^m = 0 := by exact_mod_cast ZMod.natCast_self (2^m)
  exact ⟨⟨m,by omega⟩, by simp [code,pow_add,hz]⟩

/-- Every double collision also yields a mixed collision: if 2r is a sum of
powers, either r=1 or halving both terms gives r=2^i+2^j. Then add 2^j. -/
private theorem extend (r : ℕ) (no : ∀ i j k : ℕ, r+2^i ≠ 2^j+2^k) :
    IsSidonSet (insert r powers) := by
  have one {a b c : ℕ} (ha : a ∈ powers) (hb : b ∈ powers) (hc : c ∈ powers) : r+a ≠ b+c := by
    obtain ⟨i,rfl⟩ := ha
    obtain ⟨j,rfl⟩ := hb
    obtain ⟨k,rfl⟩ := hc
    exact no i j k
  have two {a b : ℕ} (ha : a ∈ powers) (hb : b ∈ powers) : r+r ≠ a+b := by
    obtain ⟨(_|i),rfl⟩ := ha <;> obtain ⟨(_|j),rfl⟩ := hb <;> dsimp only <;> simp only [pow_zero,pow_succ] <;> intro h
    · exact no 0 0 0 (by simp; omega)
    · omega
    · omega
    · apply no j i (j+1); rw [pow_succ]; omega
  rintro a (rfl|ha) b (rfl|hb) c (rfl|hc) d (rfl|hd) he
  all_goals first | exact separated _ ha _ hb _ hc _ hd he | omega | grind

/-- Exact obstruction to adjoining an integer to the powers of two. -/
theorem criterion {r : ℕ} (hr : r ∉ powers) : IsSidonSet (insert r powers) ↔
    ∀ i j k : ℕ, r+2^i ≠ 2^j+2^k := by
  refine ⟨?_, extend r⟩
  intro hs i j k e
  have mem (i : ℕ) : 2^i ∈ insert r powers := Or.inr ⟨i,rfl⟩
  rcases hs _ (Or.inl rfl) _ (mem i) _ (mem j) _ (mem k) e with h|h
  · exact hr ⟨j,h.1.symm⟩
  · exact hr ⟨k,h.1.symm⟩

private theorem modular (r m : ℕ)
    (mix : ∀ i j k, (r : ZMod (2^m)) ≠ code m i + code m j - code m k) : IsSidonSet (insert r powers) := by
  apply extend
  intro i j k he
  have rep (j : ℕ) := repr (x := 2^j) ⟨j,rfl⟩ m
  obtain ⟨u,hu⟩ := rep j
  obtain ⟨v,hv⟩ := rep k
  obtain ⟨w,hw⟩ := rep i
  apply mix u v w
  rw [← hu,← hv,← hw, eq_sub_iff_add_eq]
  exact_mod_cast congrArg (Nat.cast : ℕ → ZMod (2^m)) he

/-- Each exceptional residue is the sum of an unordered pair of power residues minus a third. -/
theorem exceptions (m : ℕ) : by classical exact
    ((range (2^m)).filter fun r => ¬ IsSidonSet (insert r powers)).card ≤ (m+2).choose 2 * (m+1) := by
  classical
  let T := Sym2 (I m) × I m
  let sum := Sym2.lift ⟨fun i j => code m i + code m j, fun _ _ => add_comm ..⟩
  let f (t : T) := (sum t.1 - code m t.2).val
  calc _ ≤ (univ.image f).card := by
          apply card_le_card
          intro r hr
          obtain ⟨lt,bad⟩ := mem_filter.mp hr
          by_contra hn
          apply bad (modular r m fun i j k e => hn (mem_image.mpr ⟨(s(i,j),k),mem_univ _,?_⟩))
          exact (congrArg ZMod.val e).symm.trans (ZMod.val_natCast_of_lt (mem_range.mp lt))
       _ ≤ (univ : Finset T).card := card_image_le
       _ = _ := by simp [T,I,Sym2.card]

end DyadicSidon
open DyadicSidon

theorem OMA.solution : type_of% @OMA.S_oeis_a374527.main := by
  intro k hk h2
  let r := (4^k-1)/3
  have hp : 0 < (4:ℕ)^k := by positivity
  have hm : 4^k%3 = 1 := by rw [Nat.pow_mod]; simp
  have eq : 3*r+1 = 4^k := by dsimp [r]; omega
  rcases k with _|_|_|k
  · omega
  · refine ⟨by decide,0,rfl,by omega,?_⟩
    rintro a ⟨j,hj,rfl⟩ b ⟨i,hi,rfl⟩ c ⟨l,hl,rfl⟩ d ⟨u,hu,rfl⟩ _
    simp_all
  · omega
  have h64 : r % 64 = 21 := by rw [show k+1+1+1 = 3+k by omega,pow_add] at eq; omega
  have odd : r%2=1 := by omega
  refine ⟨⟨r/2,by omega⟩, 2*(k+3)+1, ?_⟩
  have first : collatzStep r = 2^(2*(k+3)) := by simpa [collatzStep,odd,pow_mul] using eq
  have trace (j : ℕ) (hj : j ≤ 2*(k+3)) : collatzStep^[j+1] r = 2^(2*(k+3)-j) := by
    induction j with
    | zero => simpa using first
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih (by omega), show 2*(k+3)-j = (2*(k+3)-(j+1))+1 by omega, pow_succ]
      simp [collatzStep]
  refine ⟨by simpa using trace (2*(k+3)) le_rfl, ?_, ?_⟩
  · rintro (_|j) hj
    · simpa using (show r ≠ 1 by omega)
    · rw [trace j (by omega)]; exact (Nat.one_lt_two_pow (by omega)).ne'
  · have hr : (r : ZMod (2^6)) = 21 := (ZMod.natCast_eq_natCast_iff ..).mpr h64
    have hs := modular r 6 (by rw [hr]; decide +kernel)
    have incl {x} (hx : ∃ j ≤ 2*(k+3)+1, collatzStep^[j] r = x) : x ∈ insert r powers := by
      obtain ⟨(_|j),hj,rfl⟩ := hx
      · exact Or.inl rfl
      · exact Or.inr ⟨_, (trace j (by omega)).symm⟩
    exact fun a ha b hb c hc d hd => hs a (incl ha) b (incl hb) c (incl hc) d (incl hd)
