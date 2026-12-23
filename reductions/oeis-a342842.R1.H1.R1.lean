import OMAReductions.R_oeis_a342842_R1

/-!
For OEIS A342842, accelerate the reverse map until the next application of
the branch with division by three. In every block of 3^d consecutive
parameters, exactly 2^d residue classes still survive d accelerated inputs.
An excluded class reaches a multiple of three within 2d+2 ordinary steps.
The remaining question is whether an integer can belong to all the nested
survivor sets. The surviving proportion tends to zero.

Sources: https://oeis.org/A342842 and https://oeis.org/A342369.
-/

namespace ReverseRowResidues

/-- One step accelerated to the next exceptional branch of the reverse map. -/
private def advance (n : ℕ) : ℕ :=
  if n % 3 = 1 then (4*n-1)/3 else (2*n-1)/3

/-- Surviving depth d means that the first d accelerated inputs avoid multiples of three. -/
private def survives : ℕ → ℕ → Bool
  | 0, _ => true
  | d+1, n => decide (n%3 ≠ 0) && survives d (advance n)

private theorem advance_pos {n : ℕ} (hn : 0 < n) (_hr : n%3 ≠ 0) : 0 < advance n := by
  unfold advance
  split <;> omega

private theorem advance_progression (v b : ℕ) (hb : 0 < b) :
    advance (3*v + b) = (if b%3 = 1 then 4 else 2)*v + advance b := by
  unfold advance
  split <;> split <;> omega

theorem periodic (d v b : ℕ) (hb : 0 < b) :
    survives d (3^d*v+b) = survives d b := by
  induction d generalizing v b with
  | zero => rfl
  | succ d ih =>
    rw [pow_succ]
    have he : 3^d*3*v+b = 3*(3^d*v)+b := by ring
    rw [he]
    have hr : (3*(3^d*v)+b)%3 = b%3 := by omega
    simp only [survives,hr]
    by_cases hd : b%3=0
    · simp [hd]
    · simp only [decide_eq_true hd, Bool.true_and]
      rw [advance_progression _ _ hb]
      rw [show (if b%3=1 then 4 else 2)*(3^d*v)+advance b =
        3^d*((if b%3=1 then 4 else 2)*v)+advance b by ring]
      exact ih _ _ (advance_pos hb hd)

private theorem sum_triples (f : ℕ → ℕ) (N : ℕ) :
    (∑ i ∈ Finset.range (3*N), f i) =
    (∑ i ∈ Finset.range N, f (3*i)) +
    (∑ i ∈ Finset.range N, f (3*i+1)) +
    (∑ i ∈ Finset.range N, f (3*i+2)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 3*(N+1) = 3*N+2+1 by omega]
    simp only [Finset.sum_range_succ]
    omega

theorem sum_surviving (d a b : ℕ) (ha : a%3 ≠ 0) (hb : 0 < b) :
    (∑ t ∈ Finset.range (3^d), if survives d (a*t+b) then 1 else 0) = 2^d := by
  induction d generalizing a b with
  | zero => simp [survives]
  | succ d ih =>
    rw [pow_succ', sum_triples]
    have branch (i : ℕ) :
        (∑ t ∈ Finset.range (3^d), if survives (d+1) (a*(3*t+i)+b) then 1 else 0) =
        if (a*i+b)%3=0 then 0 else 2^d := by
      let c := a*i+b
      have hc : 0 < c := by dsimp [c]; omega
      change _ = if c%3=0 then 0 else 2^d
      have lin (t : ℕ) : a*(3*t+i)+b = 3*(a*t)+c := by dsimp [c]; ring
      have rem (t : ℕ) : (3*(a*t)+c)%3=c%3 := by omega
      simp only [lin,survives,rem]
      by_cases hr : c%3=0
      · simp [hr]
      · simp only [decide_eq_true hr, Bool.true_and, if_neg hr]
        simp_rw [advance_progression _ _ hc, ← Nat.mul_assoc]
        apply ih _ _ _ (advance_pos hc hr)
        split <;> omega
    have s0 := branch 0
    have s1 := branch 1
    have s2 := branch 2
    simp only [add_zero,mul_zero,zero_add,mul_one] at s0 s1 s2
    rw [s0,s1,s2,pow_succ]
    have ar := Nat.mod_lt a (by decide : 0<3)
    have br := Nat.mod_lt b (by decide : 0<3)
    have h1 : (a+b)%3 = (a%3 + b%3)%3 := Nat.add_mod _ _ _
    have h2 : (a*2+b)%3 = (a%3 * 2 + b%3)%3 := by
      rw [Nat.add_mod, Nat.mul_mod a 2 3, Nat.mod_add_mod]
    rw [h1,h2]
    interval_cases ea : a%3 <;> interval_cases eb : b%3 <;> simp_all <;> omega

private theorem failure_iff (d n : ℕ) :
    survives d n = false ↔ ∃ j < d, 3 ∣ advance^[j] n := by
  induction d generalizing n with
  | zero => simp [survives]
  | succ d ih =>
    by_cases hr : n%3=0
    · constructor
      · intro _
        exact ⟨0,by omega,Nat.dvd_of_mod_eq_zero hr⟩
      · intro _
        simp [survives,hr]
    · simp only [survives,decide_eq_true hr,Bool.true_and,ih]
      constructor
      · rintro ⟨j,hj,hd⟩
        exact ⟨j+1,by omega,by rwa [Function.iterate_succ_apply]⟩
      · rintro ⟨j,hj,hd⟩
        cases j with
        | zero => exact False.elim (hr (Nat.mod_eq_zero_of_dvd hd))
        | succ j => exact ⟨j,by omega,by rwa [Function.iterate_succ_apply] at hd⟩

/-- Surviving classes of the parameter p−1 after d accelerated inputs. -/
private def residues (d : ℕ) : Finset ℕ :=
  (Finset.range (3^d)).filter (fun t => survives d (8*t+5))

theorem card_residues (d : ℕ) : (residues d).card = 2^d := by
  simpa [residues,Finset.sum_boole] using sum_surviving d 8 5 (by decide) (by decide)

end ReverseRowResidues

namespace OMA.R_oeis_a342842_R1_H1_R1

open OMA.S_oeis_a342842 ReverseRowResidues

private theorem advance_iter {n : ℕ} (hn : 0 < n) (hr : n%3 ≠ 0) :
    ∃ j ≤ 2, advance n = step^[j] n := by
  by_cases h : n%3=1
  · refine ⟨2, by decide, ?_⟩
    simp only [Function.iterate_succ_apply',Function.iterate_zero,id_eq,advance,if_pos h]
    have h₂ : (2*n)%3=2 := by omega
    rw [step,step,if_neg (show n%3≠2 by omega),if_pos h₂]
    omega
  · refine ⟨1, by decide, ?_⟩
    simp only [Function.iterate_one,advance,if_neg h,step,if_pos (show n%3=2 by omega)]

private theorem reaches (d n : ℕ) (hn : 0 < n) (hd : survives d n = false) :
    ∃ j ≤ 2*d, 3 ∣ step^[j] n := by
  induction d generalizing n with
  | zero => simp [survives] at hd
  | succ d ih =>
    by_cases h : n%3=0
    · exact ⟨0, Nat.zero_le _, Nat.dvd_of_mod_eq_zero h⟩
    · have ha : 0 < advance n := by
        unfold advance
        split <;> omega
      obtain ⟨j,hj,he⟩ := advance_iter hn h
      obtain ⟨k,hk,hdvd⟩ := ih _ ha (by simpa [survives,h] using hd)
      exact ⟨k+j,by omega,by rwa [Function.iterate_add_apply, ← he]⟩

private theorem periodic_parameter (d t : ℕ) :
    survives d (8*t+5) = survives d (8*(t%3^d)+5) := by
  have he : 8*t+5 = 3^d*(8*(t/3^d))+(8*(t%3^d)+5) := by
    have eq := Nat.mod_add_div t (3^d)
    calc
      8*t+5 = 8*((t%3^d)+3^d*(t/3^d))+5 := by rw [eq]
      _ = _ := by ring
  rw [he,periodic _ _ _ (by omega)]

/-- A test for leaving the surviving classes that uses only the explicit arithmetic map. -/
theorem excluded_iff (d t : ℕ) : t%3^d ∉ residues d ↔
    ∃ j < d, 3 ∣ (fun n : ℕ => if n%3=1 then (4*n-1)/3 else (2*n-1)/3)^[j] (8*t+5) := by
  change _ ↔ ∃ j < d, 3 ∣ advance^[j] (8*t+5)
  rw [← failure_iff,periodic_parameter]
  simp [residues,Nat.mod_lt t (show 0 < 3^d by positivity)]

/-- An excluded residue class gives a certificate within two ordinary steps
per accelerated input, after two initial steps to reach 8t+5. -/
theorem reaches_of_excluded (d t : ℕ) (h : t % 3^d ∉ residues d) :
    ∃ j ≤ 2*d+2, 3 ∣ iterateAt (t+1,j) := by
  have hm := Nat.mod_lt t (show 0 < 3^d by positivity)
  have hr : survives d (8*(t%3^d)+5) = false := by
    simpa [residues,hm] using h
  have hz : survives d (8*t+5) = false := (periodic_parameter d t).trans hr
  obtain ⟨j,hj,hjv⟩ := reaches d (8*t+5) (by omega) hz
  have hs : step^[2] (6*(t+1)-2) = 8*t+5 := by
    simp only [Function.iterate_succ_apply', Function.iterate_zero,id_eq]
    have hp : (6*(t+1)-2)%3 ≠ 2 := by omega
    have hq : (2*(6*(t+1)-2))%3 = 2 := by omega
    rw [step,step,if_neg hp,if_pos hq]
    omega
  exact ⟨j+2,by omega,by simpa [iterateAt, Function.iterate_add_apply,hs] using hjv⟩

/-- In an arbitrary consecutive block of 3^d rows, at most 2^d can
avoid multiples of three throughout the first 2d+2 ordinary steps. -/
theorem bound_unresolved_block (d m : ℕ) (B : Finset ℕ)
    (hB : B ⊆ Finset.range (3^d))
    (hbad : ∀ t ∈ B, ∀ j ≤ 2*d+2, ¬3 ∣ iterateAt (m+t+1,j)) :
    B.card ≤ 2^d := by
  let good := (Finset.range (3^d)).filter (fun t => survives d (8*t+(8*m+5)))
  have count : good.card = 2^d := by
    dsimp only [good]
    rw [Finset.card_filter]
    exact sum_surviving d 8 (8*m+5) (by decide) (by omega)
  rw [← count]
  apply Finset.card_le_card
  intro t ht
  apply Finset.mem_filter.mpr
  refine ⟨hB ht, ?_⟩
  have hres : (m+t)%3^d ∈ residues d := by
    by_contra h
    obtain ⟨j,hj,hd⟩ := reaches_of_excluded d (m+t) h
    exact hbad t ht j hj hd
  have h := (Finset.mem_filter.mp hres).2
  change survives d (8*((m+t)%3^d)+5) = true at h
  rw [← periodic_parameter] at h
  simpa only [show 8*(m+t)+5 = 8*t+(8*m+5) by ring] using h

/-- The 5000 rows tabulated in A340407 reach a multiple of three
within 38 ordinary steps. -/
def H1 : Prop :=
  ∀ t : Fin 5000, ∃ j : Fin 39, 3 ∣ iterateAt (t.val+1, j.val)

/-- Past the tabulation, no integer remains in every surviving class. -/
def H2 : Prop := ∀ t : ℕ, 5000 ≤ t → ∃ d : ℕ, t % 3^d ∉ residues d

theorem main : H1 → H2 → OMA.R_oeis_a342842_R1.H1 := by
  intro base tail p hp
  let t := p-1
  have he : t+1 = p := Nat.sub_add_cancel hp
  by_cases ht : t < 5000
  · obtain ⟨j,hj⟩ := base ⟨t,ht⟩
    exact ⟨j, by simpa only [he] using hj⟩
  · obtain ⟨d,hd⟩ := tail t (by omega)
    obtain ⟨j,_,hj⟩ := reaches_of_excluded d t hd
    exact ⟨j, by rwa [he] at hj⟩

end OMA.R_oeis_a342842_R1_H1_R1
