import OMAStatements.S_oeis_a061062

-- Complete refutation (counterexample p = 20879) of OEIS A061062 via chunked modular verification
-- Author: Paul Roulleau (@Solfanbtc) via Antigravity NEON-SWARM FACTORY v3

open OMA.S_oeis_a061062

private def sm2 (m : ℕ) : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ
  | (k, f, s) =>
    let k' := k + 1
    let f' := (f * k') % m
    let s' := (s + f' * f') % m
    (k', f', s')

private def ip2 {α : Type} (f : α → α) : ℕ → α → α
  | 0, x => f x
  | d + 1, x => ip2 f d (ip2 f d x)

private def mi2 (m : ℕ) (st : ℕ × ℕ × ℕ) : Prop :=
  st.2.1 = st.1.factorial % m ∧
    st.2.2 = (∑ j ∈ Finset.range (st.1 + 1), j.factorial ^ 2) % m

private lemma si2 (m : ℕ) {st : ℕ × ℕ × ℕ} (h : mi2 m st) :
    mi2 m (sm2 m st) := by
  rcases st with ⟨k, f, s⟩
  obtain ⟨hf, hs⟩ := h
  dsimp only [mi2, sm2] at hf hs ⊢
  have hfac : f * (k + 1) % m = (k + 1).factorial % m := by
    rw [hf, Nat.factorial_succ, mul_comm (k + 1), Nat.mod_mul_mod]
  refine ⟨hfac, ?_⟩
  rw [Finset.sum_range_succ, sq, hs, hfac]
  simp [Nat.add_mod, Nat.mul_mod]

private lemma ii2 (m : ℕ) (d : ℕ) :
    ∀ st, mi2 m st → mi2 m (ip2 (sm2 m) d st) := by
  induction d with
  | zero => intro st h; exact si2 m h
  | succ d ih => intro st h; exact ih _ (ih st h)

private lemma cs3 {d : ℕ} {a b : ℕ × ℕ × ℕ}
    (ha : mi2 20879 a) (heq : ip2 (sm2 20879) d a = b) : mi2 20879 b := by
  rw [← heq]
  exact ii2 20879 d a ha

private lemma iv0 : mi2 20879 (0, 1, 1) := by unfold mi2; simp

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
private lemma ib41 : mi2 20879 (20878, 20878, 0) := by
  have h1 : mi2 20879 (1024, 9046, 13568) := cs3 (d := 10) iv0 (by decide)
  have h2 : mi2 20879 (2048, 17526, 16933) := cs3 (d := 10) h1 (by decide)
  have h3 : mi2 20879 (3072, 5563, 20553) := cs3 (d := 10) h2 (by decide)
  have h4 : mi2 20879 (4096, 8127, 18976) := cs3 (d := 10) h3 (by decide)
  have h5 : mi2 20879 (5120, 4252, 763) := cs3 (d := 10) h4 (by decide)
  have h6 : mi2 20879 (6144, 15667, 20276) := cs3 (d := 10) h5 (by decide)
  have h7 : mi2 20879 (7168, 2341, 6864) := cs3 (d := 10) h6 (by decide)
  have h8 : mi2 20879 (8192, 1196, 1460) := cs3 (d := 10) h7 (by decide)
  have h9 : mi2 20879 (9216, 3999, 7252) := cs3 (d := 10) h8 (by decide)
  have h10 : mi2 20879 (10240, 8924, 7855) := cs3 (d := 10) h9 (by decide)
  have h11 : mi2 20879 (11264, 6454, 1893) := cs3 (d := 10) h10 (by decide)
  have h12 : mi2 20879 (12288, 9905, 8101) := cs3 (d := 10) h11 (by decide)
  have h13 : mi2 20879 (13312, 9572, 17792) := cs3 (d := 10) h12 (by decide)
  have h14 : mi2 20879 (14336, 5736, 15084) := cs3 (d := 10) h13 (by decide)
  have h15 : mi2 20879 (15360, 15369, 3998) := cs3 (d := 10) h14 (by decide)
  have h16 : mi2 20879 (16384, 64, 14317) := cs3 (d := 10) h15 (by decide)
  have h17 : mi2 20879 (17408, 14668, 2371) := cs3 (d := 10) h16 (by decide)
  have h18 : mi2 20879 (18432, 980, 18743) := cs3 (d := 10) h17 (by decide)
  have h19 : mi2 20879 (19456, 2147, 14623) := cs3 (d := 10) h18 (by decide)
  have h20 : mi2 20879 (20480, 10295, 20046) := cs3 (d := 10) h19 (by decide)
  have h21 : mi2 20879 (20736, 9365, 1064) := cs3 (d := 8) h20 (by decide)
  have h22 : mi2 20879 (20864, 17184, 16906) := cs3 (d := 7) h21 (by decide)
  have h23 : mi2 20879 (20872, 20850, 424) := cs3 (d := 3) h22 (by decide)
  have h24 : mi2 20879 (20876, 10439, 20877) := cs3 (d := 2) h23 (by decide)
  have h25 : mi2 20879 (20878, 20878, 0) := cs3 (d := 1) h24 (by decide)
  exact h25

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a061062.main) := by
  intro hmain
  have hp : Nat.Prime 20879 := by norm_num
  have hnot := hmain 20879 hp (by decide)
  have hdvd : 20879 ∣ a 20878 := by
    rw [Nat.dvd_iff_mod_eq_zero]
    simpa [a] using ib41.2.symm
  exact hnot hdvd
