import OMAReductions.R_Erdos5_erdos_5_variants_banks_freiberg_maynard_R1_H1_R1
import Mathlib.Data.Nat.Dist
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Tactic

-- Credit: @OriRune. Uses: @RobVanProd (#445876, finite reserve cleanup).
-- Banks–Freiberg–Maynard, arXiv:1404.5094, Lemmas 5.1 and 5.2.
namespace OMA.R_Erdos5_erdos_5_variants_banks_freiberg_maynard_R1_H1_R1_H2_R1

open Finset Real

/-- Preliminary sieve with a numerical survivor budget. The small primes
already cover every unwanted shift except U. Larger primes up to y are free
for the final assignment, with one place allowed for the exceptional prime. -/
def H1 : Prop :=
  ∀ c : ℝ, 0 < c → ∀ k : ℕ, 1 ≤ k → ∀ β : Fin k → ℝ, Monotone β → (∀ i, 0 ≤ β i) →
    ∀ x : ℝ, 1 ≤ x → ∃ y₀ C : ℝ, ∀ (y z : ℝ) (Z : ℕ), y₀ ≤ y →
      (∀ i, 2 * y * (1 + (1 + β i) * x) ≤ 2 * z) →
      2 * z ≤ y * log (log y) / log (log (log y)) →
      (Z = 1 ∨ (Z.Prime ∧ c * log z ≤ (Z : ℝ))) →
      ∃ (B : ℕ) (U : Finset ℕ) (old : ℕ → ℕ) (h : Fin k → ℕ),
        Function.Injective h ∧
        (∀ p : ℕ, p.Prime → ∃ r : ℕ, ∀ i, ¬ p ∣ h i + r) ∧
        (∀ i, 0 < h i ∧ (h i : ℝ) ≤ z) ∧
        (∀ i j, i < j → ∀ p : ℕ, p.Prime → (p : ℤ) ∣ (h j : ℤ) - (h i : ℤ) → (p : ℝ) ≤ y) ∧
        (∀ i, |(h i : ℝ) - (β i * x * y + y)| ≤ C * y * exp (-(log y) ^ ((1 : ℝ) / 4))) ∧
        z ≤ (B : ℝ) * B ∧
        U.card + k + Nat.primeCounting B + 1 ≤ Nat.primeCounting ⌊y⌋₊ ∧
        (∀ u ∈ U, (u : ℝ) ≤ z ∧ ∀ i, h i ≠ u) ∧
        (∀ p : ℕ, p.Prime → p ≤ B → (p : ℝ) ≤ y → p ≠ Z → ∀ i, ¬ p ∣ h i + old p) ∧
        (∀ g : ℕ, 0 < g → (g : ℝ) ≤ z → g ∉ U → (∀ i, h i ≠ g) →
          ∃ p : ℕ, p.Prime ∧ p ≤ B ∧ (p : ℝ) ≤ y ∧ p ≠ Z ∧ p ∣ g + old p)

/-- Finite reserve-prime sieve completion, proved below. -/
def H2 : Prop :=
  ∀ (B : ℕ) (P H U : Finset ℕ),
    (∀ p ∈ P, p.Prime ∧ B < p) →
    (∀ h ∈ H, h ≤ B*B) → (∀ u ∈ U, u ≤ B*B ∧ u ∉ H) →
    U.card + H.card ≤ P.card → ∀ old : ℕ → ℕ, (∀ p ∈ P, ∀ h ∈ H, ¬ p ∣ h+old p) →
    ∃ a : ℕ → ℕ, (∀ p ∉ P, a p = old p) ∧
      (∀ u ∈ U, ∃ p ∈ P, p ∣ u+a p) ∧ (∀ p ∈ P, ∀ h ∈ H, ¬ p ∣ h+a p)

private theorem divides_dist {h u p : ℕ} (hc : u ≡ h [MOD p]) : p ∣ Nat.dist u h := by
  rcases le_total u h with e | e
  · rw [Nat.dist_eq_sub_of_le e]
    exact (Nat.modEq_iff_dvd' e).mp hc
  · rw [Nat.dist_eq_sub_of_le_right e]
    exact (Nat.modEq_iff_dvd' e).mp hc.symm

/-- Two distinct primes above B cannot both identify the same two distinct
shifts in a window of length at most B squared. -/
private theorem one_conflict (P : Finset ℕ) {u h B : ℕ} (ne : u ≠ h)
    (hu : u ≤ B*B) (hh : h ≤ B*B)
    (pool : ∀ p ∈ P, p.Prime ∧ B < p) :
    (P.filter (fun p => u ≡ h [MOD p])).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro p hp q hq
  obtain ⟨hpP,ep⟩ := Finset.mem_filter.mp hp
  obtain ⟨hqP,eq⟩ := Finset.mem_filter.mp hq
  by_contra ne'
  have div := ((Nat.coprime_primes (pool p hpP).1 (pool q hqP).1).2 ne').mul_dvd_of_dvd_of_dvd
    (divides_dist ep) (divides_dist eq)
  have dp : 0 < Nat.dist u h := by simp [Nat.dist]; omega
  have bound : Nat.dist u h ≤ B*B := by simp [Nat.dist]; omega
  have gt : B*B < p*q := calc
    B*B < (B+1)*(B+1) := by nlinarith
    _ ≤ p*q := Nat.mul_le_mul (pool p hpP).2 (pool q hqP).2
  exact (not_lt_of_ge ((Nat.le_of_dvd dp div).trans bound)) gt

/-- A finite reserve of primes above B can cover each leftover shift with its
own prime, avoiding all protected shifts, throughout a window of length B².
The reserve can in particular be prefiltered by an upper cutoff or exceptions. -/
theorem match_reserve (B : ℕ) (P H U : Finset ℕ)
    (pool : ∀ p ∈ P, p.Prime ∧ B < p)
    (keptBounds : ∀ h ∈ H, h ≤ B*B) (leftover : ∀ u ∈ U, u ≤ B*B ∧ u ∉ H)
    (budget : U.card + H.card ≤ P.card) :
    ∃ f : ℕ → ℕ, Set.InjOn f (↑U : Set ℕ) ∧
      ∀ u ∈ U, f u ∈ P ∧ ∀ h ∈ H, ¬ u ≡ h [MOD f u] := by
  classical
  induction U using Finset.induction_on with
  | empty => exact ⟨id, by simp, by simp⟩
  | @insert u U hu ih =>
    have size : (insert u U).card = U.card+1 := Finset.card_insert_of_notMem hu
    obtain ⟨f,inj,ok⟩ := ih (fun v hv => leftover v (mem_insert_of_mem hv)) (by omega)
    let C (h : ℕ) := P.filter (fun p => u ≡ h [MOD p])
    have window := leftover u (mem_insert_self _ _)
    have each (h : ℕ) (hh : h ∈ H) : (C h).card ≤ 1 :=
      one_conflict P (fun e => window.2 (e ▸ hh)) window.1 (keptBounds h hh) pool
    have few : (H.biUnion C).card ≤ H.card := calc
      _ ≤ ∑ h ∈ H, (C h).card := Finset.card_biUnion_le
      _ ≤ ∑ _h ∈ H, 1 := Finset.sum_le_sum each
      _ = _ := by simp
    have short : ((U.image f) ∪ H.biUnion C).card < P.card := by
      have := Finset.card_union_le (U.image f) (H.biUnion C)
      have := Finset.card_image_le (s := U) (f := f)
      omega
    obtain ⟨p,hp,free⟩ := Finset.exists_mem_notMem_of_card_lt_card short
    have fresh : ∀ v ∈ U, p ≠ f v := by
      intro v hv e
      exact free (mem_union_left _ (mem_image.mpr ⟨v,hv,e.symm⟩))
    refine ⟨Function.update f u p, ?_, ?_⟩
    · intro v hv w hw e
      by_cases dv : v = u
      · by_cases dw : w = u
        · exact dv.trans dw.symm
        · have wU := (Finset.mem_insert.mp hw).resolve_left dw
          exact False.elim (fresh w wU (by simpa [dv,Function.update,dw] using e))
      · have vU := (Finset.mem_insert.mp hv).resolve_left dv
        by_cases dw : w = u
        · exact False.elim (fresh v vU (by simpa [dw,Function.update,dv] using e.symm))
        · have wU := (Finset.mem_insert.mp hw).resolve_left dw
          exact inj vU wU (by simpa [Function.update,dv,dw] using e)
    · intro v hv
      rcases mem_insert.mp hv with rfl | hv
      · rw [Function.update_self]
        refine ⟨hp,fun h hh e => free (mem_union_right _ ?_)⟩
        exact mem_biUnion.mpr ⟨h,hh,mem_filter.mpr ⟨hp,e⟩⟩
      · have d : v ≠ u := fun e => hu (e ▸ hv)
        simpa [Function.update,d] using ok v hv

theorem finite_completion : H2 := by
  intro B P H U pool keptBounds leftover budget old safe
  classical
  obtain ⟨f,inj,ok⟩ := match_reserve B P H U pool keptBounds leftover budget
  let used (p : ℕ) := ∃ u ∈ U, f u = p
  let a (p : ℕ) := if e : used p then p - (e.choose % p) else old p
  have cancel {p : ℕ} (e : used p) : p ∣ e.choose + a p := by
    have hp : 0 < p := (pool p (e.choose_spec.2 ▸ (ok _ e.choose_spec.1).1)).1.pos
    have E := (Nat.mod_modEq e.choose p).symm.add_right (p-(e.choose%p))
    rw [Nat.add_sub_of_le (Nat.mod_lt _ hp).le] at E
    simpa [a,e] using Nat.modEq_zero_iff_dvd.mp (E.trans Nat.modulus_modEq_zero)
  refine ⟨a,?_,?_,?_⟩
  · intro p hp
    have e : ¬ used p := fun t => hp (t.choose_spec.2 ▸ (ok _ t.choose_spec.1).1)
    simp [a,e]
  · intro u hu
    have e : used (f u) := ⟨u,hu,rfl⟩
    refine ⟨f u,(ok u hu).1,?_⟩
    have eq : e.choose = u := inj e.choose_spec.1 hu e.choose_spec.2
    simpa only [eq] using cancel e
  · intro p hp h hh d
    by_cases e : used p
    · have nc := (ok _ e.choose_spec.1).2 h hh
      rw [e.choose_spec.2] at nc
      exact nc (Nat.ModEq.add_right_cancel' _ ((cancel e).modEq_zero_nat.trans d.modEq_zero_nat.symm))
    · exact safe p hp h hh (by simpa [a,e] using d)

theorem main : H1 → H2 → OMA.R_Erdos5_erdos_5_variants_banks_freiberg_maynard_R1_H1_R1.H2 := by
  classical
  intro preliminary cleanup c hc k hk β hβ β0 x hx
  obtain ⟨y₀,C,pre⟩ := preliminary c hc k hk β hβ β0 x hx
  refine ⟨max y₀ 0,C,?_⟩
  intro y z Z hy lower upper exc
  have hy0 := (le_max_right y₀ 0).trans hy
  obtain ⟨B,U,old,h,inj,adm,loc,smooth,approx,span,count,rest,safe,cover⟩ :=
    pre y z Z ((le_max_left _ _).trans hy) lower upper exc
  let H := univ.image h
  let P := Nat.primesLE ⌊y⌋₊ \ insert Z (Nat.primesLE B)
  have pool (p : ℕ) : p ∈ P ↔ p.Prime ∧ B < p ∧ (p : ℝ) ≤ y ∧ p ≠ Z := by
    simp only [P,mem_sdiff,Nat.mem_primesLE,mem_insert,Nat.le_floor_iff hy0]
    grind
  have cap : U.card + H.card ≤ P.card := by
    have a := Finset.card_le_card_sdiff_add_card (s := Nat.primesLE ⌊y⌋₊) (t := insert Z (Nat.primesLE B))
    have b := Finset.card_insert_le Z (Nat.primesLE B)
    have d : H.card ≤ k := by simpa [H] using (Finset.card_image_le (s := univ) (f := h))
    rw [Nat.primesLE_card_eq_primeCounting] at a b
    change Nat.primeCounting ⌊y⌋₊ ≤ P.card + _ at a
    omega
  have hmem (i : Fin k) : h i ∈ H := mem_image_of_mem h (mem_univ i)
  have small {t : ℕ} (le : (t : ℝ) ≤ z) : t ≤ B*B := by exact_mod_cast le.trans span
  choose r hr using adm
  let initial (p : ℕ) := if p ∈ P then (if hp : p.Prime then r p hp else 0) else old p
  obtain ⟨a,unch,eliminate,keep⟩ := cleanup B P H U
    (fun p hp => ⟨((pool p).1 hp).1, ((pool p).1 hp).2.1⟩)
    (by intro v hv; obtain ⟨i,_,rfl⟩ := mem_image.mp hv; exact small (loc i).2)
    (by intro u hu; refine ⟨small (rest u hu).1,?_⟩; rintro hv
        obtain ⟨i,_,e⟩ := mem_image.mp hv; exact (rest u hu).2 i e)
    cap initial (by
      intro p hp v hv
      obtain ⟨i,_,rfl⟩ := mem_image.mp hv
      simpa [initial,hp,((pool p).1 hp).1] using hr p ((pool p).1 hp).1 i)
  have unchanged {p : ℕ} (hp : p ≤ B) : a p = old p := by
    have off : p ∉ P := fun t => (not_lt_of_ge hp) ((pool p).1 t).2.1
    simpa [initial,off] using unch p off
  refine ⟨a,h,inj,(fun p pp => ⟨r p pp, hr p pp⟩),?_,loc,smooth,approx⟩
  intro g hg gz
  constructor
  · rintro ⟨i,rfl⟩ p pp py ne
    by_cases pB : p ≤ B
    · rw [unchanged pB]
      exact safe p pp pB py ne i
    · exact keep p ((pool p).2 ⟨pp,lt_of_not_ge pB,py,ne⟩) _ (hmem i)
  · intro survives
    by_contra! none
    by_cases gu : g ∈ U
    · obtain ⟨p,hp,d⟩ := eliminate g gu
      obtain ⟨pp,_,py,ne⟩ := (pool p).1 hp
      exact survives p pp py ne d
    · obtain ⟨p,pp,pB,py,ne,d⟩ := cover g hg gz gu none
      exact survives p pp py ne ((unchanged pB).symm ▸ d)

end OMA.R_Erdos5_erdos_5_variants_banks_freiberg_maynard_R1_H1_R1_H2_R1
