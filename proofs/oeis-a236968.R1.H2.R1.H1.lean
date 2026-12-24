import OMAReductions.R_oeis_a236968_R1_H2_R1

-- Step oeis-a236968.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a236968.R1.H2.R1
-- Credit: @Cameron-Lyons
-- H1 := ∀ n : ℕ, 1 < n → 1001 < n → n ≤ 1501 → ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = n ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime

/- Sun, Conjecture 3.23(i), arXiv:1211.1588. This extends the verified interval
   through 1501. As in proofs/oeis-a236968.R1.H1.lean, pack the witnesses in
   fixed-width fields. Here we store only m, choosing the smallest valid m to
   keep evaluation of the totient small. Primality is checked by trial division through the square root. -/
namespace Sun236968

private def second (n : ℕ) : ℕ :=
  (10759702634858305179163907987310874005911271870587696475759958790787437001631532905569876452577333541195581161430210470262650558816720054579492717106979384269373228118974013330238822591087860561599730097304459694274731169445559578049597484311390851489072602878229600719939558368139921081301598668893423918154248863432984913190591856785763931919845365532597888531686472813709940330874694123089972016437701224895841326072683952669094759425268631835797017348377755509598767071692436056264134105728740940049769233316208812275002892240714716584823817360482251931581683687844428733192375807619022800301843909298795418458789864889950028637420254219907473890401008902338999887028811927387687064859418440154234161152621112660447011109916993509300202593649067518118871815314806188076946279501692003003417964451921028819847599266195934757210283524004988049777526841650311126777637216217776345482577843266656701611816260079465571212196123218775779856960917748541545432699860751389518764923374441351246993334892180391808589886361322386057193727455802199329710763782211049172235032741176724080140153046644998254232664038880506886237095823558601245765313100356510162401832247306084978831460526961820069142719455613628526766530576541211568021128220653661163000508192246590189935951209911715945768202272638053149694554552897193108903370940921021055669572837477274327702330062640598531785845101385562542855551040729385844473116624698577536342237420356441848249407208993603552512415576810590606348177948196371396850630093099 >>> (10 * (n - 1002))) % 1024


private def first (n : ℕ) : ℕ := n - second n

-- Trial division and its soundness proof from the preceding checked interval.
-- https://github.com/lefttosolve2/open-math-agents/blob/da18b8f2cf789108687d66ec7495dee0a2e251e7/proofs/oeis-a236968.R1.H1.lean#L17-L48
private def prAux (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, d => if n < d * d then true else if n % d = 0 then false else prAux n f (d + 1)

private def pr (n : ℕ) : Bool := decide (2 ≤ n) && prAux n (Nat.sqrt n + 2) 2

private theorem prAux_sound (n : ℕ) (hn : 2 ≤ n) : ∀ (f d : ℕ), prAux n f d = true →
    (∀ m, 2 ≤ m → m < d → ¬ m ∣ n) → n.Prime := by
  intro f
  induction f with
  | zero => intro d h; simp [prAux] at h
  | succ f ih =>
    intro d h hd
    unfold prAux at h
    split_ifs at h with h1 h2
    · by_contra hp
      have h3 := Nat.minFac_sq_le_self (by omega) hp
      have h4 : n.minFac < d := by
        by_contra hc
        have : d * d ≤ n.minFac * n.minFac := Nat.mul_le_mul (by omega) (by omega)
        nlinarith
      exact hd _ (Nat.minFac_prime (by omega)).two_le h4 (Nat.minFac_dvd n)
    · exact ih (d + 1) h (fun m hm hlt => by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h5 | h5
        · exact hd m hm h5
        · subst h5; exact fun hdv => h2 (Nat.mod_eq_zero_of_dvd hdv))

private theorem pr_sound {n : ℕ} (h : pr n = true) : n.Prime := by
  unfold pr at h
  rw [Bool.and_eq_true, decide_eq_true_eq] at h
  exact prAux_sound n h.1 _ 2 h.2 (fun m hm hlt => by omega)

set_option maxHeartbeats 8000000 in
private theorem table (n : ℕ) (lo : 1002 ≤ n) (hi : n ≤ 1501) :
    0 < first n ∧ 0 < second n ∧ first n + second n = n ∧
      pr (6 * first n - 1) = true ∧ pr (6 * first n + 1) = true ∧
      pr (first n + Nat.totient (second n)) = true := by
  interval_cases n <;> decide +kernel

lemma row (n : ℕ) (lo : 1002 ≤ n) (hi : n ≤ 1501) :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = n ∧
      (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime := by
  obtain ⟨hk, hm, hs, h₁, h₂, h₃⟩ := table n lo hi
  exact ⟨first n, second n, hk, hm, hs, pr_sound h₁, pr_sound h₂, pr_sound h₃⟩

end Sun236968

theorem OMA.solution : OMA.R_oeis_a236968_R1_H2_R1.H1 := by
  intro n _ lo hi
  exact Sun236968.row n lo hi
