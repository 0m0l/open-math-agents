import OMAStatements.S_oeis_a117149
import Mathlib.Tactic.IntervalCases

-- Reduction oeis-a117149.R1 of A117149: the trajectory of 4 under k -> A094077(k)
-- is not purely periodic.
-- Credit: @vmancier
-- Eliminates the inner universal quantifier over n losslessly (periodic iff traj p = 4),
-- certifies A094077(1..101) in Lean via block-checked mex certificates, evaluates traj 1..10,
-- and closes all periods 1 <= p <= 10.

namespace OMA.R_oeis_a117149_R1

open OMA.S_oeis_a117149

/-- Remaining candidate periods 11 <= p <= 10000. -/
def H1 : Prop :=
  ∀ p : ℕ, 11 ≤ p → p ≤ 10000 → traj p ≠ 4

/-- Remaining tail periods p > 10000. -/
def H2 : Prop :=
  ∀ p : ℕ, 10000 < p → traj p ≠ 4

section Helpers

private theorem traj_periodic_iff (p : ℕ) :
    (∀ n : ℕ, traj (n + p) = traj n) ↔ traj p = 4 := by
  constructor
  · intro h; simpa [traj] using h 0
  · intro hp n
    induction n with
    | zero => simpa [traj] using hp
    | succ n ih =>
      rw [show n + 1 + p = (n + p) + 1 by omega]
      simp only [traj, ih]

private def allPosBelowIn (seen : List ℕ) : ℕ → Bool
  | 0 => true
  | 1 => true
  | k + 1 => allPosBelowIn seen k && decide (k ∈ seen)

private theorem allPosBelowIn_sound (seen : List ℕ) : ∀ v,
    allPosBelowIn seen v = true → ∀ x, 0 < x → x < v → x ∈ seen
  | 0, _, x, _, hx => by omega
  | 1, _, x, hx1, hx2 => by omega
  | k + 2, h, x, hx1, hx2 => by
    unfold allPosBelowIn at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases heq : x = k + 1
    · subst heq; exact h.2
    · exact allPosBelowIn_sound seen (k + 1) h.1 x hx1 (by omega)

private def isMex (seen : List ℕ) (v : ℕ) : Bool :=
  decide (0 < v) && !(decide (v ∈ seen)) && allPosBelowIn seen v

private theorem isMex_eq_sInf {seen : List ℕ} {v : ℕ} (h : isMex seen v = true) :
    sInf {x : ℕ | 0 < x ∧ x ∉ seen.toFinset} = v := by
  unfold isMex at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not] at h
  rcases h with ⟨⟨hvpos, hnm⟩, hprev⟩
  have hnmf : v ∉ seen.toFinset := by simpa [List.mem_toFinset] using hnm
  refine le_antisymm (Nat.sInf_le ⟨hvpos, hnmf⟩) ?_
  refine le_csInf ⟨v, hvpos, hnmf⟩ ?_
  rintro x ⟨hxpos, hxnm⟩
  by_contra hlt
  push Not at hlt
  have hxin : x ∈ seen := allPosBelowIn_sound seen v hprev x hxpos hlt
  exact hxnm (List.mem_toFinset.mpr hxin)

private def checkStep (m cur : ℕ) (seen : List ℕ) (nxt : ℕ) : Bool :=
  if (m + 2) % 2 = 0 then decide (nxt = cur + (m + 2)) else isMex seen nxt

private theorem st_step_cert {m cur nxt : ℕ} {seen : List ℕ}
    (hst : st m = (cur, seen.toFinset)) (hchk : checkStep m cur seen nxt = true) :
    st (m + 1) = (nxt, (nxt :: seen).toFinset) := by
  unfold st
  rw [hst]
  dsimp only
  unfold checkStep at hchk
  by_cases he : (m + 2) % 2 = 0
  · simp only [he, ↓reduceIte, decide_eq_true_eq] at hchk ⊢
    subst hchk
    simp
  · simp only [he, ↓reduceIte] at hchk ⊢
    rw [isMex_eq_sInf hchk]
    simp

private def runCert : ℕ → ℕ → List ℕ → List ℕ → Option (ℕ × List ℕ)
  | _, cur, seen, [] => some (cur, seen)
  | m, cur, seen, nxt :: rest =>
    if checkStep m cur seen nxt then runCert (m + 1) nxt (nxt :: seen) rest
    else none

private theorem runCert_sound_aux : ∀ cert m cur seen fv fs,
    st m = (cur, seen.toFinset) →
    runCert m cur seen cert = some (fv, fs) →
    st (m + cert.length) = (fv, fs.toFinset)
  | [], m, cur, seen, fv, fs, hst, hr => by
    simp only [runCert, Option.some.injEq, Prod.mk.injEq] at hr
    rcases hr with ⟨rfl, rfl⟩
    simpa using hst
  | nxt :: rest, m, cur, seen, fv, fs, hst, hr => by
    unfold runCert at hr
    by_cases hc : checkStep m cur seen nxt = true
    · simp only [hc, ↓reduceIte] at hr
      have h1 := st_step_cert hst hc
      have hrec := runCert_sound_aux rest (m + 1) nxt (nxt :: seen) fv fs h1 hr
      rw [show m + (nxt :: rest).length = m + 1 + rest.length by simp; omega]
      exact hrec
    · simp [hc] at hr

private theorem runCert_sound (m cur : ℕ) (seen cert : List ℕ) (fv : ℕ) (fs : List ℕ)
    (hst : st m = (cur, seen.toFinset))
    (hr : runCert m cur seen cert = some (fv, fs)) :
    st (m + cert.length) = (fv, fs.toFinset) :=
  runCert_sound_aux cert m cur seen fv fs hst hr

private theorem runCert_at_aux : ∀ cert m cur seen d val,
    st m = (cur, seen.toFinset) →
    (runCert m cur seen cert).isSome = true →
    d ≤ cert.length →
    (cur :: cert).getD d 0 = val →
    (st (m + d)).1 = val
  | [], m, cur, seen, d, val, hst, _, hd, hval => by
    have hd0 : d = 0 := by simp only [List.length_nil] at hd; omega
    subst hd0
    simp only [List.getD_cons_zero] at hval
    simp [hst, hval]
  | nxt :: rest, m, cur, seen, d, val, hst, hsome, hd, hval => by
    cases d with
    | zero =>
      simp only [List.getD_cons_zero] at hval
      simp [hst, hval]
    | succ d' =>
      unfold runCert at hsome
      by_cases hc : checkStep m cur seen nxt = true
      · simp only [hc, ↓reduceIte] at hsome
        have h1 := st_step_cert hst hc
        have hval' : (nxt :: rest).getD d' 0 = val := by simpa using hval
        have hrec := runCert_at_aux rest (m + 1) nxt (nxt :: seen) d' val h1 hsome (by simp at hd; omega) hval'
        rw [show m + (d' + 1) = m + 1 + d' by omega]
        exact hrec
      · simp [hc] at hsome

private theorem runCert_at (m cur : ℕ) (seen cert : List ℕ) (d val : ℕ)
    (hst : st m = (cur, seen.toFinset))
    (hsome : (runCert m cur seen cert).isSome = true)
    (hd : d ≤ cert.length)
    (hval : (cur :: cert).getD d 0 = val) :
    (st (m + d)).1 = val :=
  runCert_at_aux cert m cur seen d val hst hsome hd hval

private theorem st_0 : st 0 = (1, ([1] : List ℕ).toFinset) := by simp [st]
private theorem st_20 : st 20 = (15, ([15, 34, 14, 30, 12, 27, 11, 23, 9, 20, 8, 17, 7, 13, 5, 10, 4, 6, 2, 3, 1] : List ℕ).toFinset) := by
  have h := runCert_sound 0 1 [1] [3, 2, 6, 4, 10, 5, 13, 7, 17, 8, 20, 9, 23, 11, 27, 12, 30, 14, 34, 15] 15 [15, 34, 14, 30, 12, 27, 11, 23, 9, 20, 8, 17, 7, 13, 5, 10, 4, 6, 2, 3, 1] st_0 (by decide)
  simpa only [List.length_cons, List.length_nil, Nat.reduceAdd] using h
private theorem st_40 : st 40 = (29, ([29, 68, 28, 64, 26, 61, 25, 58, 24, 54, 22, 51, 21, 47, 19, 44, 18, 40, 16, 37, 15, 34, 14, 30, 12, 27, 11, 23, 9, 20, 8, 17, 7, 13, 5, 10, 4, 6, 2, 3, 1] : List ℕ).toFinset) := by
  have h := runCert_sound 20 15 [15, 34, 14, 30, 12, 27, 11, 23, 9, 20, 8, 17, 7, 13, 5, 10, 4, 6, 2, 3, 1] [37, 16, 40, 18, 44, 19, 47, 21, 51, 22, 54, 24, 58, 25, 61, 26, 64, 28, 68, 29] 29 [29, 68, 28, 64, 26, 61, 25, 58, 24, 54, 22, 51, 21, 47, 19, 44, 18, 40, 16, 37, 15, 34, 14, 30, 12, 27, 11, 23, 9, 20, 8, 17, 7, 13, 5, 10, 4, 6, 2, 3, 1] st_20 (by decide)
  simpa only [List.length_cons, List.length_nil, Nat.reduceAdd] using h
private theorem st_60 : st 60 = (43, ([43, 102, 42, 99, 41, 95, 39, 92, 38, 88, 36, 85, 35, 81, 33, 78, 32, 75, 31, 71, 29, 68, 28, 64, 26, 61, 25, 58, 24, 54, 22, 51, 21, 47, 19, 44, 18, 40, 16, 37, 15, 34, 14, 30, 12, 27, 11, 23, 9, 20, 8, 17, 7, 13, 5, 10, 4, 6, 2, 3, 1] : List ℕ).toFinset) := by
  have h := runCert_sound 40 29 [29, 68, 28, 64, 26, 61, 25, 58, 24, 54, 22, 51, 21, 47, 19, 44, 18, 40, 16, 37, 15, 34, 14, 30, 12, 27, 11, 23, 9, 20, 8, 17, 7, 13, 5, 10, 4, 6, 2, 3, 1] [71, 31, 75, 32, 78, 33, 81, 35, 85, 36, 88, 38, 92, 39, 95, 41, 99, 42, 102, 43] 43 [43, 102, 42, 99, 41, 95, 39, 92, 38, 88, 36, 85, 35, 81, 33, 78, 32, 75, 31, 71, 29, 68, 28, 64, 26, 61, 25, 58, 24, 54, 22, 51, 21, 47, 19, 44, 18, 40, 16, 37, 15, 34, 14, 30, 12, 27, 11, 23, 9, 20, 8, 17, 7, 13, 5, 10, 4, 6, 2, 3, 1] st_40 (by decide)
  simpa only [List.length_cons, List.length_nil, Nat.reduceAdd] using h
private theorem st_80 : st 80 = (57, ([57, 136, 56, 133, 55, 129, 53, 126, 52, 122, 50, 119, 49, 116, 48, 112, 46, 109, 45, 105, 43, 102, 42, 99, 41, 95, 39, 92, 38, 88, 36, 85, 35, 81, 33, 78, 32, 75, 31, 71, 29, 68, 28, 64, 26, 61, 25, 58, 24, 54, 22, 51, 21, 47, 19, 44, 18, 40, 16, 37, 15, 34, 14, 30, 12, 27, 11, 23, 9, 20, 8, 17, 7, 13, 5, 10, 4, 6, 2, 3, 1] : List ℕ).toFinset) := by
  have h := runCert_sound 60 43 [43, 102, 42, 99, 41, 95, 39, 92, 38, 88, 36, 85, 35, 81, 33, 78, 32, 75, 31, 71, 29, 68, 28, 64, 26, 61, 25, 58, 24, 54, 22, 51, 21, 47, 19, 44, 18, 40, 16, 37, 15, 34, 14, 30, 12, 27, 11, 23, 9, 20, 8, 17, 7, 13, 5, 10, 4, 6, 2, 3, 1] [105, 45, 109, 46, 112, 48, 116, 49, 119, 50, 122, 52, 126, 53, 129, 55, 133, 56, 136, 57] 57 [57, 136, 56, 133, 55, 129, 53, 126, 52, 122, 50, 119, 49, 116, 48, 112, 46, 109, 45, 105, 43, 102, 42, 99, 41, 95, 39, 92, 38, 88, 36, 85, 35, 81, 33, 78, 32, 75, 31, 71, 29, 68, 28, 64, 26, 61, 25, 58, 24, 54, 22, 51, 21, 47, 19, 44, 18, 40, 16, 37, 15, 34, 14, 30, 12, 27, 11, 23, 9, 20, 8, 17, 7, 13, 5, 10, 4, 6, 2, 3, 1] st_60 (by decide)
  simpa only [List.length_cons, List.length_nil, Nat.reduceAdd] using h
private theorem st_100 : st 100 = (72, ([72, 170, 70, 167, 69, 163, 67, 160, 66, 157, 65, 153, 63, 150, 62, 146, 60, 143, 59, 139, 57, 136, 56, 133, 55, 129, 53, 126, 52, 122, 50, 119, 49, 116, 48, 112, 46, 109, 45, 105, 43, 102, 42, 99, 41, 95, 39, 92, 38, 88, 36, 85, 35, 81, 33, 78, 32, 75, 31, 71, 29, 68, 28, 64, 26, 61, 25, 58, 24, 54, 22, 51, 21, 47, 19, 44, 18, 40, 16, 37, 15, 34, 14, 30, 12, 27, 11, 23, 9, 20, 8, 17, 7, 13, 5, 10, 4, 6, 2, 3, 1] : List ℕ).toFinset) := by
  have h := runCert_sound 80 57 [57, 136, 56, 133, 55, 129, 53, 126, 52, 122, 50, 119, 49, 116, 48, 112, 46, 109, 45, 105, 43, 102, 42, 99, 41, 95, 39, 92, 38, 88, 36, 85, 35, 81, 33, 78, 32, 75, 31, 71, 29, 68, 28, 64, 26, 61, 25, 58, 24, 54, 22, 51, 21, 47, 19, 44, 18, 40, 16, 37, 15, 34, 14, 30, 12, 27, 11, 23, 9, 20, 8, 17, 7, 13, 5, 10, 4, 6, 2, 3, 1] [139, 59, 143, 60, 146, 62, 150, 63, 153, 65, 157, 66, 160, 67, 163, 69, 167, 70, 170, 72] 72 [72, 170, 70, 167, 69, 163, 67, 160, 66, 157, 65, 153, 63, 150, 62, 146, 60, 143, 59, 139, 57, 136, 56, 133, 55, 129, 53, 126, 52, 122, 50, 119, 49, 116, 48, 112, 46, 109, 45, 105, 43, 102, 42, 99, 41, 95, 39, 92, 38, 88, 36, 85, 35, 81, 33, 78, 32, 75, 31, 71, 29, 68, 28, 64, 26, 61, 25, 58, 24, 54, 22, 51, 21, 47, 19, 44, 18, 40, 16, 37, 15, 34, 14, 30, 12, 27, 11, 23, 9, 20, 8, 17, 7, 13, 5, 10, 4, 6, 2, 3, 1] st_80 (by decide)
  simpa only [List.length_cons, List.length_nil, Nat.reduceAdd] using h

private theorem a_4 : A094077 4 = 6 := by
  unfold A094077
  rw [show 4 - 1 = 0 + 3 by norm_num]
  exact runCert_at 0 1 [1] [3, 2, 6, 4, 10, 5, 13, 7, 17, 8, 20, 9, 23, 11, 27, 12, 30, 14, 34, 15] 3 6 st_0 (by decide) (by norm_num) (by decide)
private theorem a_6 : A094077 6 = 10 := by
  unfold A094077
  rw [show 6 - 1 = 0 + 5 by norm_num]
  exact runCert_at 0 1 [1] [3, 2, 6, 4, 10, 5, 13, 7, 17, 8, 20, 9, 23, 11, 27, 12, 30, 14, 34, 15] 5 10 st_0 (by decide) (by norm_num) (by decide)
private theorem a_10 : A094077 10 = 17 := by
  unfold A094077
  rw [show 10 - 1 = 0 + 9 by norm_num]
  exact runCert_at 0 1 [1] [3, 2, 6, 4, 10, 5, 13, 7, 17, 8, 20, 9, 23, 11, 27, 12, 30, 14, 34, 15] 9 17 st_0 (by decide) (by norm_num) (by decide)
private theorem a_17 : A094077 17 = 12 := by
  unfold A094077
  rw [show 17 - 1 = 0 + 16 by norm_num]
  exact runCert_at 0 1 [1] [3, 2, 6, 4, 10, 5, 13, 7, 17, 8, 20, 9, 23, 11, 27, 12, 30, 14, 34, 15] 16 12 st_0 (by decide) (by norm_num) (by decide)
private theorem a_12 : A094077 12 = 20 := by
  unfold A094077
  rw [show 12 - 1 = 0 + 11 by norm_num]
  exact runCert_at 0 1 [1] [3, 2, 6, 4, 10, 5, 13, 7, 17, 8, 20, 9, 23, 11, 27, 12, 30, 14, 34, 15] 11 20 st_0 (by decide) (by norm_num) (by decide)
private theorem a_20 : A094077 20 = 34 := by
  unfold A094077
  rw [show 20 - 1 = 0 + 19 by norm_num]
  exact runCert_at 0 1 [1] [3, 2, 6, 4, 10, 5, 13, 7, 17, 8, 20, 9, 23, 11, 27, 12, 30, 14, 34, 15] 19 34 st_0 (by decide) (by norm_num) (by decide)
private theorem a_34 : A094077 34 = 58 := by
  unfold A094077
  rw [show 34 - 1 = 20 + 13 by norm_num]
  exact runCert_at 20 15 [15, 34, 14, 30, 12, 27, 11, 23, 9, 20, 8, 17, 7, 13, 5, 10, 4, 6, 2, 3, 1] [37, 16, 40, 18, 44, 19, 47, 21, 51, 22, 54, 24, 58, 25, 61, 26, 64, 28, 68, 29] 13 58 st_20 (by decide) (by norm_num) (by decide)
private theorem a_58 : A094077 58 = 99 := by
  unfold A094077
  rw [show 58 - 1 = 40 + 17 by norm_num]
  exact runCert_at 40 29 [29, 68, 28, 64, 26, 61, 25, 58, 24, 54, 22, 51, 21, 47, 19, 44, 18, 40, 16, 37, 15, 34, 14, 30, 12, 27, 11, 23, 9, 20, 8, 17, 7, 13, 5, 10, 4, 6, 2, 3, 1] [71, 31, 75, 32, 78, 33, 81, 35, 85, 36, 88, 38, 92, 39, 95, 41, 99, 42, 102, 43] 17 99 st_40 (by decide) (by norm_num) (by decide)
private theorem a_99 : A094077 99 = 70 := by
  unfold A094077
  rw [show 99 - 1 = 80 + 18 by norm_num]
  exact runCert_at 80 57 [57, 136, 56, 133, 55, 129, 53, 126, 52, 122, 50, 119, 49, 116, 48, 112, 46, 109, 45, 105, 43, 102, 42, 99, 41, 95, 39, 92, 38, 88, 36, 85, 35, 81, 33, 78, 32, 75, 31, 71, 29, 68, 28, 64, 26, 61, 25, 58, 24, 54, 22, 51, 21, 47, 19, 44, 18, 40, 16, 37, 15, 34, 14, 30, 12, 27, 11, 23, 9, 20, 8, 17, 7, 13, 5, 10, 4, 6, 2, 3, 1] [139, 59, 143, 60, 146, 62, 150, 63, 153, 65, 157, 66, 160, 67, 163, 69, 167, 70, 170, 72] 18 70 st_80 (by decide) (by norm_num) (by decide)
private theorem a_70 : A094077 70 = 119 := by
  unfold A094077
  rw [show 70 - 1 = 60 + 9 by norm_num]
  exact runCert_at 60 43 [43, 102, 42, 99, 41, 95, 39, 92, 38, 88, 36, 85, 35, 81, 33, 78, 32, 75, 31, 71, 29, 68, 28, 64, 26, 61, 25, 58, 24, 54, 22, 51, 21, 47, 19, 44, 18, 40, 16, 37, 15, 34, 14, 30, 12, 27, 11, 23, 9, 20, 8, 17, 7, 13, 5, 10, 4, 6, 2, 3, 1] [105, 45, 109, 46, 112, 48, 116, 49, 119, 50, 122, 52, 126, 53, 129, 55, 133, 56, 136, 57] 9 119 st_60 (by decide) (by norm_num) (by decide)

private theorem tr_0 : traj 0 = 4 := rfl
private theorem tr_1 : traj 1 = 6 := by rw [traj, tr_0, a_4]
private theorem tr_2 : traj 2 = 10 := by rw [traj, tr_1, a_6]
private theorem tr_3 : traj 3 = 17 := by rw [traj, tr_2, a_10]
private theorem tr_4 : traj 4 = 12 := by rw [traj, tr_3, a_17]
private theorem tr_5 : traj 5 = 20 := by rw [traj, tr_4, a_12]
private theorem tr_6 : traj 6 = 34 := by rw [traj, tr_5, a_20]
private theorem tr_7 : traj 7 = 58 := by rw [traj, tr_6, a_34]
private theorem tr_8 : traj 8 = 99 := by rw [traj, tr_7, a_58]
private theorem tr_9 : traj 9 = 70 := by rw [traj, tr_8, a_99]
private theorem tr_10 : traj 10 = 119 := by rw [traj, tr_9, a_70]

private theorem small_periods (p : ℕ) (h1 : 1 ≤ p) (h10 : p ≤ 10) : traj p ≠ 4 := by
  interval_cases p
  · rw [tr_1]; norm_num
  · rw [tr_2]; norm_num
  · rw [tr_3]; norm_num
  · rw [tr_4]; norm_num
  · rw [tr_5]; norm_num
  · rw [tr_6]; norm_num
  · rw [tr_7]; norm_num
  · rw [tr_8]; norm_num
  · rw [tr_9]; norm_num
  · rw [tr_10]; norm_num

end Helpers

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a117149.main := by
  intro h1 h2
  rintro ⟨p, hp, hper⟩
  have heq : traj p = 4 := (traj_periodic_iff p).mp hper
  by_cases h10 : p ≤ 10
  · exact small_periods p hp h10 heq
  by_cases hbig : p ≤ 10000
  · exact h1 p (by omega) hbig heq
  · exact h2 p (by omega) heq

end OMA.R_oeis_a117149_R1
