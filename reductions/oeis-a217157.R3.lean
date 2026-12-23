import OMAStatements.S_oeis_a217157

-- Credit: @retiredrats
/-! Chai Wah Wu's adjacent-digit conjecture, A217157. The earlier reduction
R1.H1.R2 (PR 128141) gives exponent 15 for
multiples of 25. Here exponent 13 suffices. For arbitrary multiples of five,
a second binary certificate leaves only 120 residues of the quotient modulo
32768 at exponent 15. The checks use divisibility of integer powers, including
an explicit bound that prevents reading past the most significant digit. -/
namespace OMA.R_oeis_a217157_R3
open OMA.S_oeis_a217157

private def wins (n L : ℕ) := ∃ k : ℕ, 1 ≤ k ∧ k ≤ L ∧ HasRepeatedDigit (n^k)

/-- The exceptional binary residues of n/5 left by this certificate. -/
private def remaining : List ℕ := [51, 717, 983, 1065, 1357, 1577, 1833, 2099, 2263, 3031, 3113, 3625, 4045, 4055, 4137, 4147, 4567, 5079, 5161, 5325, 5929, 6093, 6359, 6615, 6835, 6963, 7475, 8141, 8151, 8233, 8243, 8909, 9175, 9257, 9421, 9549, 9769, 10291, 10455, 11059, 11223, 11305, 11817, 12237, 12247, 12329, 12339, 13271, 13353, 13517, 14121, 14285, 14551, 14807, 15027, 15319, 15401, 15667, 16333, 16343, 16425, 16435, 17101, 17367, 17449, 17741, 17961, 18217, 18483, 18647, 19251, 19415, 19497, 20429, 20439, 20521, 20531, 20951, 21463, 21545, 21709, 22313, 22477, 22999, 23219, 23347, 23511, 23593, 23859, 24525, 24535, 24617, 24627, 25293, 25805, 25933, 26153, 26409, 26675, 26839, 27443, 27607, 27689, 28201, 28621, 28631, 28713, 28723, 29143, 29655, 29737, 30505, 30669, 30935, 31191, 31411, 31703, 31785, 32051, 32717]

private def digit (n i : ℕ) := n / 10^i % 10

private theorem cut_digit (x i d : ℕ) (h : i < d) : digit (x % 10^d) i = digit x i := by
  have split : 10^d = 10^i * 10^(d-i) := by rw [←pow_add]; congr 1; omega
  have hdiv : 10 ∣ (10:ℕ)^(d-i) := dvd_pow_self _ (by omega)
  simp only [digit, split, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ hdiv]

private theorem repeat_of_digit {n i : ℕ} (size : 10^(i+1) ≤ n)
    (eq : digit n i = digit n (i+1)) : HasRepeatedDigit n := by
  have hlen := (Nat.lt_digits_length_iff (by decide : 1 < 10) n).2 size
  refine ⟨i,hlen,?_⟩
  rw [←List.getD_eq_getElem _ 0 (by omega), ←List.getD_eq_getElem _ 0 hlen,
    Nat.getD_digits _ _ (by decide), Nat.getD_digits _ _ (by decide)]
  exact eq

private inductive Cert where
  | win (exponent position : ℕ)
  | rest
  | fork (low high : Cert)

-- A node concerns u ≡ r mod m, with the original integer equal to f*u.
-- At a winning leaf, scaling the modulus of u^k by f^k fixes both digits.
private def verify (f L : ℕ) (allowed : List ℕ) : Cert → ℕ → ℕ → Bool
  | .win k j, r, m => decide (1 ≤ k ∧ k ≤ L ∧ 10^(j+2) ∣ f^k*m ∧
      10^(j+1) ≤ 100^k ∧ digit ((f*r)^k) j = digit ((f*r)^k) (j+1))
  | .rest, r, m => decide (m = 32768 ∧ r ∈ allowed)
  | .fork l h, r, m => verify f L allowed l r (m+m) && verify f L allowed h (r+m) (m+m)

private theorem lift_residue {u m r : ℕ} (hm : 0 < m) (hr : u % m = r) :
    u % (m+m) = r ∨ u % (m+m) = r+m := by
  let s := u % (m+m)
  have hs : s < m+m := Nat.mod_lt _ (by omega)
  have hres : s % m = r := (Nat.mod_mod_of_dvd u (dvd_add (dvd_refl m) (dvd_refl m))).trans hr
  by_cases h : s < m
  · exact Or.inl (by simpa only [Nat.mod_eq_of_lt h] using hres)
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hres
    exact Or.inr (show s = r+m by omega)

private theorem verify_sound (f L : ℕ) (allowed : List ℕ) (u : ℕ) (large : 100 ≤ f*u)
    (tree : Cert) (r m : ℕ) (hm : 0 < m) (hr : u % m = r)
    (h : verify f L allowed tree r m = true) : wins (f*u) L ∨ u % 32768 ∈ allowed := by
  induction tree generalizing r m with
  | rest =>
    obtain ⟨rfl,mem⟩ := of_decide_eq_true h
    exact Or.inr (hr ▸ mem)
  | fork low high ih₁ ih₂ =>
    obtain ⟨lo,hi⟩ := Bool.and_eq_true_iff.mp h
    rcases lift_residue hm hr with a | b
    · exact ih₁ _ _ (by omega) a lo
    · exact ih₂ _ _ (by omega) b hi
  | win k j =>
    obtain ⟨hk,hL,hd,hsize,he⟩ := of_decide_eq_true h
    have hmod : u ≡ r [MOD m] := by
      change u % m = r % m
      simp only [← hr, Nat.mod_mod]
    have heq : (f*u)^k ≡ (f*r)^k [MOD 10^(j+2)] := by
      simpa only [mul_pow] using (((hmod.pow k).mul_left' (f^k)).of_dvd hd)
    have transDigit (i : ℕ) (hi : i < j+2) : digit ((f*u)^k) i = digit ((f*r)^k) i := by
      rw [←cut_digit ((f*u)^k) i (j+2) hi, ←cut_digit ((f*r)^k) i (j+2) hi]
      exact congrArg (fun z => digit z i) heq
    exact Or.inl ⟨k,hk,hL,repeat_of_digit (hsize.trans (Nat.pow_le_pow_left large k))
      ((transDigit j (by omega)).trans (he.trans (transDigit (j+1) (by omega)).symm))⟩

private def tree25 : Cert := (.fork (.fork (.win 1 0) (.win 2 0)) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.win 4 6) (.win 4 6)) (.win 9 5)) (.fork (.win 5 5) (.win 10 5))) (.fork (.fork (.fork (.fork (.win 10 7) (.win 10 7)) (.win 13 6)) (.win 7 5)) (.fork (.win 6 5) (.win 6 5)))) (.fork (.fork (.fork (.fork (.win 9 6) (.win 5 6)) (.fork (.win 7 6) (.win 11 6))) (.fork (.fork (.fork (.fork (.fork (.fork (.win 7 10) (.win 9 10)) (.fork (.fork (.win 8 11) (.win 8 11)) (.fork (.win 8 11) (.win 7 11)))) (.fork (.fork (.win 10 10) (.win 10 10)) (.fork (.win 6 10) (.win 6 10)))) (.fork (.fork (.win 11 9) (.win 7 9)) (.fork (.win 9 9) (.win 13 9)))) (.fork (.fork (.win 5 8) (.win 9 8)) (.fork (.win 7 8) (.win 11 8)))) (.fork (.fork (.win 5 7) (.win 9 7)) (.fork (.win 7 7) (.win 11 7))))) (.fork (.fork (.win 9 5) (.win 5 5)) (.fork (.win 7 5) (.win 11 5))))) (.fork (.fork (.fork (.fork (.win 11 5) (.win 9 5)) (.fork (.win 5 5) (.win 6 5))) (.fork (.fork (.win 5 5) (.fork (.win 9 6) (.fork (.fork (.fork (.win 6 9) (.win 6 9)) (.fork (.win 7 9) (.fork (.win 7 10) (.win 11 10)))) (.fork (.win 9 8) (.fork (.win 9 9) (.fork (.win 7 10) (.win 13 10))))))) (.fork (.fork (.fork (.fork (.win 7 8) (.fork (.fork (.win 8 10) (.win 8 10)) (.fork (.win 6 10) (.win 6 10)))) (.win 11 7)) (.win 5 6)) (.win 7 5)))) (.fork (.fork (.fork (.win 4 5) (.win 4 5)) (.fork (.win 4 5) (.win 4 5))) (.fork (.fork (.win 7 5) (.win 5 5)) (.fork (.win 11 5) (.win 13 5)))))) (.fork (.fork (.fork (.fork (.fork (.win 13 5) (.win 11 5)) (.fork (.win 5 5) (.win 7 5))) (.fork (.fork (.win 4 5) (.win 4 5)) (.fork (.win 4 5) (.win 4 5)))) (.fork (.fork (.fork (.win 7 5) (.fork (.win 5 6) (.fork (.win 11 7) (.fork (.fork (.fork (.win 6 10) (.win 6 10)) (.fork (.win 8 10) (.win 8 10))) (.win 7 8))))) (.fork (.fork (.fork (.fork (.fork (.fork (.win 13 10) (.win 7 10)) (.win 9 9)) (.win 9 8)) (.fork (.fork (.fork (.win 11 10) (.win 7 10)) (.win 7 9)) (.fork (.win 6 9) (.win 6 9)))) (.win 9 6)) (.win 5 5))) (.fork (.fork (.win 6 5) (.win 5 5)) (.fork (.win 9 5) (.win 11 5))))) (.fork (.fork (.fork (.fork (.win 11 5) (.win 7 5)) (.fork (.win 5 5) (.win 9 5))) (.fork (.fork (.fork (.fork (.win 11 7) (.win 7 7)) (.fork (.win 9 7) (.win 5 7))) (.fork (.fork (.fork (.win 11 8) (.win 7 8)) (.fork (.win 9 8) (.win 5 8))) (.fork (.fork (.fork (.win 13 9) (.win 9 9)) (.fork (.win 7 9) (.win 11 9))) (.fork (.fork (.fork (.win 6 10) (.win 6 10)) (.fork (.win 10 10) (.win 10 10))) (.fork (.fork (.fork (.win 7 11) (.win 8 11)) (.fork (.win 8 11) (.win 8 11))) (.fork (.win 9 10) (.win 7 10))))))) (.fork (.fork (.win 11 6) (.win 7 6)) (.fork (.win 5 6) (.win 9 6))))) (.fork (.fork (.fork (.win 6 5) (.win 6 5)) (.fork (.win 7 5) (.fork (.win 13 6) (.fork (.win 10 7) (.win 10 7))))) (.fork (.fork (.win 10 5) (.win 5 5)) (.fork (.win 9 5) (.fork (.win 4 6) (.win 4 6)))))))))
private def tree5 : Cert := (.fork (.fork (.win 2 0) (.win 2 0)) (.fork (.fork (.fork (.fork (.fork (.fork (.win 7 5) (.fork (.win 8 6) (.win 8 6))) (.fork (.win 9 5) (.win 15 5))) (.fork (.fork (.win 7 5) (.win 10 5)) (.fork (.win 11 5) (.win 13 5)))) (.fork (.fork (.fork (.win 14 5) (.win 7 5)) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.win 15 13) .rest) (.fork .rest .rest)) (.fork (.fork .rest .rest) (.fork .rest .rest))) (.win 13 10)) (.fork (.fork (.fork (.fork .rest .rest) (.fork .rest (.win 15 13))) (.fork (.fork .rest .rest) (.fork .rest .rest))) (.fork (.fork (.fork .rest .rest) (.fork .rest .rest)) (.fork (.fork (.win 15 13) .rest) (.fork .rest .rest))))) (.fork (.win 15 9) (.fork (.fork (.fork (.fork .rest .rest) (.fork .rest .rest)) (.win 13 11)) (.fork (.fork (.fork .rest (.win 15 13)) (.fork .rest .rest)) (.win 15 11))))) (.fork (.win 13 8) (.fork (.win 11 9) (.fork (.fork (.fork (.fork .rest .rest) (.fork (.win 15 13) .rest)) (.fork (.fork .rest .rest) (.fork .rest .rest))) (.win 13 10))))) (.win 9 6)) (.win 9 5))) (.fork (.fork (.win 11 5) (.win 9 5)) (.fork (.win 12 5) (.win 12 5))))) (.fork (.fork (.fork (.fork (.fork (.fork (.win 12 7) (.win 12 7)) (.fork (.win 12 7) (.win 9 7))) (.win 9 5)) (.fork (.win 10 5) (.win 10 5))) (.fork (.fork (.win 7 5) (.win 14 5)) (.fork (.win 11 5) (.fork (.win 9 6) (.win 12 6))))) (.fork (.fork (.fork (.fork (.fork (.win 13 7) (.win 9 7)) (.fork (.win 15 7) (.win 11 7))) (.fork (.fork (.fork (.win 15 8) (.win 11 8)) (.fork (.fork (.win 13 9) (.fork (.fork (.fork (.fork .rest .rest) (.fork .rest .rest)) (.win 15 11)) (.win 13 10))) (.win 13 8))) (.fork (.fork (.fork (.fork (.win 15 10) (.win 13 10)) (.fork (.fork (.fork (.win 15 12) (.fork .rest .rest)) (.fork (.fork .rest .rest) (.fork .rest (.win 15 13)))) (.fork (.win 13 11) (.win 14 11)))) (.fork (.fork (.fork (.fork (.fork .rest .rest) (.fork .rest .rest)) (.fork (.win 14 12) (.win 14 12))) (.fork (.win 14 11) (.win 14 11))) (.fork (.win 14 10) (.win 14 10)))) (.fork (.fork (.win 15 9) (.win 11 9)) (.fork (.win 13 9) (.fork (.fork (.fork (.win 14 12) (.win 14 12)) (.fork (.fork .rest .rest) (.fork .rest .rest))) (.fork (.fork (.fork .rest .rest) (.fork .rest .rest)) (.fork (.fork .rest .rest) (.fork .rest .rest))))))))) (.fork (.fork (.win 9 6) (.win 13 6)) (.fork (.win 15 6) (.win 11 6)))) (.fork (.fork (.win 7 5) (.win 11 5)) (.fork (.win 13 5) (.win 9 5)))))) (.fork (.fork (.fork (.fork (.fork (.win 9 5) (.win 13 5)) (.fork (.win 11 5) (.win 7 5))) (.fork (.fork (.fork (.win 11 6) (.win 15 6)) (.fork (.win 13 6) (.win 9 6))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork .rest .rest) (.fork .rest .rest)) (.fork (.fork .rest .rest) (.fork .rest .rest))) (.fork (.fork (.fork .rest .rest) (.fork .rest .rest)) (.fork (.win 14 12) (.win 14 12)))) (.win 13 9)) (.fork (.win 11 9) (.win 15 9))) (.fork (.fork (.fork (.win 14 10) (.win 14 10)) (.fork (.fork (.win 14 11) (.win 14 11)) (.fork (.fork (.win 14 12) (.win 14 12)) (.fork (.fork .rest .rest) (.fork .rest .rest))))) (.fork (.fork (.fork (.win 14 11) (.win 13 11)) (.fork (.fork (.fork (.win 15 13) .rest) (.fork .rest .rest)) (.fork (.fork .rest .rest) (.win 15 12)))) (.fork (.win 13 10) (.win 15 10))))) (.fork (.fork (.win 13 8) (.fork (.fork (.win 13 10) (.fork (.win 15 11) (.fork (.fork .rest .rest) (.fork .rest .rest)))) (.win 13 9))) (.fork (.win 11 8) (.win 15 8)))) (.fork (.fork (.win 11 7) (.win 15 7)) (.fork (.win 9 7) (.win 13 7)))))) (.fork (.fork (.fork (.fork (.win 12 6) (.win 9 6)) (.win 11 5)) (.fork (.win 14 5) (.win 7 5))) (.fork (.fork (.win 10 5) (.win 10 5)) (.fork (.win 9 5) (.fork (.fork (.win 9 7) (.win 12 7)) (.fork (.win 12 7) (.win 12 7))))))) (.fork (.fork (.fork (.fork (.win 12 5) (.win 12 5)) (.fork (.win 9 5) (.win 11 5))) (.fork (.fork (.win 9 5) (.fork (.win 9 6) (.fork (.fork (.fork (.fork (.win 13 10) (.fork (.fork (.fork .rest .rest) (.fork .rest .rest)) (.fork (.fork .rest (.win 15 13)) (.fork .rest .rest)))) (.win 11 9)) (.win 13 8)) (.fork (.fork (.fork (.fork (.win 15 11) (.fork (.fork .rest .rest) (.fork (.win 15 13) .rest))) (.fork (.win 13 11) (.fork (.fork .rest .rest) (.fork .rest .rest)))) (.win 15 9)) (.fork (.fork (.fork (.fork (.fork .rest .rest) (.fork .rest (.win 15 13))) (.fork (.fork .rest .rest) (.fork .rest .rest))) (.fork (.fork (.fork .rest .rest) (.fork .rest .rest)) (.fork (.fork (.win 15 13) .rest) (.fork .rest .rest)))) (.fork (.win 13 10) (.fork (.fork (.fork .rest .rest) (.fork .rest .rest)) (.fork (.fork .rest .rest) (.fork .rest (.win 15 13)))))))))) (.fork (.win 7 5) (.win 14 5)))) (.fork (.fork (.fork (.win 13 5) (.win 11 5)) (.fork (.win 10 5) (.win 7 5))) (.fork (.fork (.win 15 5) (.win 9 5)) (.fork (.fork (.win 8 6) (.win 8 6)) (.win 7 5))))))))

private theorem small_fives {u : ℕ} (hu : 0 < u) (hs : 5*u < 100) : wins (5*u) 13 := by
  have h : u ≤ 19 := by omega
  interval_cases u
  · exact ⟨11,by decide,by decide,repeat_of_digit (i := 5) (by decide) (by decide)⟩
  · exact ⟨2,by decide,by decide,repeat_of_digit (i := 0) (by decide) (by decide)⟩
  · exact ⟨2,by decide,by decide,repeat_of_digit (i := 1) (by decide) (by decide)⟩
  · exact ⟨2,by decide,by decide,repeat_of_digit (i := 0) (by decide) (by decide)⟩
  · exact ⟨6,by decide,by decide,repeat_of_digit (i := 6) (by decide) (by decide)⟩
  · exact ⟨2,by decide,by decide,repeat_of_digit (i := 0) (by decide) (by decide)⟩
  · exact ⟨2,by decide,by decide,repeat_of_digit (i := 1) (by decide) (by decide)⟩
  · exact ⟨2,by decide,by decide,repeat_of_digit (i := 0) (by decide) (by decide)⟩
  · exact ⟨3,by decide,by decide,repeat_of_digit (i := 2) (by decide) (by decide)⟩
  · exact ⟨2,by decide,by decide,repeat_of_digit (i := 0) (by decide) (by decide)⟩
  · exact ⟨1,by decide,by decide,repeat_of_digit (i := 0) (by decide) (by decide)⟩
  · exact ⟨2,by decide,by decide,repeat_of_digit (i := 0) (by decide) (by decide)⟩
  · exact ⟨2,by decide,by decide,repeat_of_digit (i := 1) (by decide) (by decide)⟩
  · exact ⟨2,by decide,by decide,repeat_of_digit (i := 0) (by decide) (by decide)⟩
  · exact ⟨6,by decide,by decide,repeat_of_digit (i := 9) (by decide) (by decide)⟩
  · exact ⟨2,by decide,by decide,repeat_of_digit (i := 0) (by decide) (by decide)⟩
  · exact ⟨2,by decide,by decide,repeat_of_digit (i := 1) (by decide) (by decide)⟩
  · exact ⟨2,by decide,by decide,repeat_of_digit (i := 0) (by decide) (by decide)⟩
  · exact ⟨5,by decide,by decide,repeat_of_digit (i := 8) (by decide) (by decide)⟩

/-- Every positive multiple of 25 has two equal adjacent digits at an exponent at most 13. -/
theorem multiples25 (u : ℕ) (hu : 0 < u) : wins (25*u) 13 := by
  by_cases hl : 100 ≤ 25*u
  · have c : verify 25 13 [] tree25 0 1 = true := by decide +kernel
    simpa using verify_sound 25 13 [] u hl tree25 0 1 (by decide) (Nat.mod_one u) c
  · simpa only [show 5*(5*u) = 25*u by omega] using
      small_fives (u := 5*u) (by omega) (by omega)

/-- A second certificate for the exponent-15 bound works on all multiples of 5
outside 120 binary residues of the quotient. -/
theorem multiples5 {u : ℕ} (hu : 0 < u) (out : u % 32768 ∉ remaining) : wins (5*u) 15 := by
  by_cases hl : 100 ≤ 5*u
  · have c : verify 5 15 remaining tree5 0 1 = true := by decide +kernel
    exact (verify_sound 5 15 remaining u hl tree5 0 1 (by decide) (Nat.mod_one u) c).resolve_right out
  · obtain ⟨k,hk,hb,hr⟩ := small_fives hu (by omega)
    exact ⟨k,hk,by omega,hr⟩

/-- The bases coprime to five (apart from the separately verified base 2). -/
def H1 : Prop := ∀ n : ℕ, 2 < n → ¬5 ∣ n → ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (n^k)

/-- Only the listed classes of multiples of five with valuation exactly one remain. -/
def H2 : Prop := ∀ u : ℕ, 0 < u → ¬5 ∣ u → u % 32768 ∈ remaining →
  ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*u)^k)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a217157.main := by
  intro h₁ h₂
  have general (n : ℕ) (hn : 2 < n) : wins n 15 := by
    by_cases h : 5 ∣ n
    · obtain ⟨u,rfl⟩ := h
      by_cases h5 : 5 ∣ u
      · obtain ⟨v,rfl⟩ := h5
        obtain ⟨k,hk,hL,hr⟩ := multiples25 v (by omega)
        exact ⟨k,hk,by omega,by simpa only [show 5*(5*v)=25*v by omega] using hr⟩
      · by_cases hr : u % 32768 ∈ remaining
        · exact h₂ u (by omega) h5 hr
        · exact multiples5 (by omega) hr
    · exact h₁ n hn h
  refine ⟨?_,general⟩
  intro n hn
  by_cases hn' : 2 < n
  · obtain ⟨k,hk,hL,h⟩ := general n hn'
    exact ⟨k,hk,by omega,h⟩
  · have he : n = 2 := by omega
    subst n
    exact ⟨16,by decide,by decide,repeat_of_digit (i := 2) (by decide) (by decide)⟩

end OMA.R_oeis_a217157_R3
