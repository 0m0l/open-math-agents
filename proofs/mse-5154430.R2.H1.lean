import OMAReductions.R_mse_5154430_R2

/-! Credit: @bigdegenenergy, for the finite-range reduction. -/

namespace OMA.Mse5154430Finite

-- Common multiples of the positive integers up to 10, 100, and 10000.
-- The divisibility claims about these literals are checked below.
private def c10 : ℕ := 0x9d8
private def c100 : ℕ := 0xcce3c7d6c0f418730ed656fd0b0ed388c0
private def c10000 : ℕ :=
  0x4d9664994a8f9f324be1231dd4f96dc8976d474492835255de199f3eb79d12f6b0d871ffe5022baebff916e1e31662a3960ec169aaaab712ec36ea46a5b0bcd5788295b827c1899f74a173401360e72749d17afebad030f4962f52b613c562806589bc7b3cae4377baef8802e2d7515db0cd28c92881b180918f1c180d1fbf67e0361538bcc6d0f6de6d6fa0188ff587a2ac693e71f5fcd4400f5e63f25c47bba83ddc0bb0582f4e42dc5518e563e992ebcd44d73568d3d307c130c3fdfbe1ff76c34183bed7ec65a7f457596a25de102335c50c1efac434fde5cb9e31769ada60b222682e0c2fbfe1c2ceafb812778c65db00ec044cbb091cd31352868f118ab3e09897491bbef1e83ea95a73bbbbb2ed92f375cc1f40f91da44a9631a1fbee20a002405feff8c1e32990aec0a1729f5a01ce00005bcf200dd09eac0377e3c6aa032f32349ad45fcf9c8c2b4f5999229c70621d7f3de514677b40d7fe84de9d94cd6dc18395facfbd77dc65fbf902435cfc8b989de732396b7b9677fbf686a56de9ce7dd8f2d7be80854c3e22315d2302b66f4aca9a112492b0d358823411bf8560837b17e5518b0df52b971f418571129dcf25810f3d788500cd6afe3c419fac276efd98215a1d24fcb38254f152d5fa2c352812d809f4fce220f6b0d783bb006fc5967a7d1918e6b537d715344974440dfeaa4c36e2209fa55f44d2c06ba76a6acba4f7441f5663d394260f6f9818954a7cbdff730a49430bd77608cbb6e95fecf4638beee30ef17adbe07dd6c2d2944e9144af7f116c143d14d6a7c0660524a427eb69d6199dd1ad6d46760d0e8e53cc5d721f49c0b27d3366a528fcf50d0f239719466ca13340958ad0994393973d09c4c41c4b85bb9173423997ae822cef85efb961c4e54b4f88eb660b0ed74b618f18586e068c6c914df35a9b6290bfd0551b696421a01e51cf1de13322aa273fb8a1499f40ca3dc2ffe81e9ee49c13e8f5f412ad460daaa91946e121e91f4b2152bc12c12215adcc1fdef4ac3fce332a5173ed69e9eea737e31ef52cc1c2814c3abd5d5c62a0eaf25c9d8146cb2251f6e41f77350dcd5399df3a87d17f5561bb5d83ffb6d58736f5dc668a6e905e520bb69d4f9bbe4de51879336fd4ee87de6927a4bb9ea48dc5656f5b73db9ab8c6d1737d78a35c940fdd019e1cf09ba00ecb842afc6cc685c229d5ba4150031eba08a0853ee8dc8c366e6c2acc1be18fbcc12085750586708e5efecf547a549da70556638ba2c025197100cdb50229429512e8212776e86df6edc4f8264406ebf5a6c86bc4d58dd01ed39f1fe04f81498416cef9cb6bff93f1fc11c67b67578d24fa7205eb1a59a103c8205eb59f76aed9fc4a96334448e692b96afff7f5c2575e5176c4b682b5b21696d0bb5a50f5d327ab29f66aad0036aa8d5d4db2cbbdee86b07e4a3c8d79170ceba9797d2db7d6e826aa8685a391b0256c856ed1306fed6a23cfb3306c075f8a2a1b68cef8d081a6bacc10367922ae77a59ba7577935a3753e6025054f598d605f12e449b2bb5b5cd53c3e4dda2f492cbc09641151be47bcc0046555cf3d48b3b201d394ef714f15406969d0653c0a1dd6cf246c1287a9e97461975bf7d0052174248f2bd243ef2e5a757d463597578f0a2dd03a0e68a9e9b43da75b45d58f075a2eaa3781e1fb6d5c0896f841759158feb15c85e5e65767c1409f030baff93565d31ea3c896f40a01636035853149070688ec1e7832cd37d8868fc98d6018bbd13e6091140d142e23019351d5fb3d14cf6320948f7003ac4e92a9d5668dc2fef6a0d3585e0371e0fb19d6e78ce321debe1031a701a01f754f8b965e204564835c15dda6fb0e26e50ce87b439e59580fe0514e0f9164011ae43c81ab53b0e52c9d06d97dbc420c6efd3c0f0df34a029cf3ef764c76a5404595708167c4c9f664746d59323eb207d656e38e9b797dc3d2ad4f281c2a297f554e3c190fb54ea516a5bbe01aca0bebaf9362f0aad9ad5724eb27054295b3bc69028a4ec4e44fa087650976ac7454e50617705270744ba29843e273c03257ffcd8035955b7e2eb9aa35544e026cf05b2c18ed1027c268558e5ce3e99abd04ce832800e40129a8b8f3887ab7e151bbcedc6743b56d906138fdbc46c92659222f06b8e07fd32ea05e57d4af462eb482bc6722bde5630f1e10f897a5d5c880cbbbddedf0b0ae95e412dded8fe3a5baef1920a3354298a0f800d7ae261363454ffbe07c27672dfc7beecd7a05e716b70a3eb97327064841b7b485bbc57f54a83bcf1b383717d84320941bff9b7a9a7247e2103b79cf617d80337667f1f8f46368ae488d76ccfa0dc76dce39cc51ee4f2ede5eb3e5a1b542dc5ea4a98cd6c9b7bec58a72852b040fd2498f69717d469d0c06ffba930e6fbe96b1819be2d985d453bc759d5095f754572d23aaee41087c0a1e8c1a7f56c0168049ed735a4260c708135fff6b58c3cfeb724ff97d03fe10480609b314072b39ce890c5a62dfa504069fac3b70e1ffa01699478717b8792000

-- Balanced conjunction over an interval of length 2^k.
private def checkRange (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, s => f s
  | k + 1, s => checkRange f k s && checkRange f k (s + 2 ^ k)

private theorem checkRange_sound (f : ℕ → Bool) (k s n : ℕ)
    (h : checkRange f k s = true) (hl : s ≤ n) (hr : n < s + 2 ^ k) : f n = true := by
  induction k generalizing s with
  | zero =>
    have : n = s := by simpa using (show n = s by simp at hr; omega)
    subst n
    exact h
  | succ k ih =>
    simp only [checkRange, Bool.and_eq_true] at h
    rw [pow_succ] at hr
    by_cases hmid : n < s + 2 ^ k
    · exact ih s h.1 hl hmid
    · exact ih (s + 2 ^ k) h.2 (by omega) (by omega)

private def checkMultiple (b c d : ℕ) : Bool :=
  if d = 0 ∨ b < d then true else c % d == 0

private theorem multiple_sound {b c k : ℕ}
    (h : checkRange (checkMultiple b c) k 0 = true) (hb : b < 2 ^ k)
    (d : ℕ) (hd : 0 < d) (hdb : d ≤ b) : d ∣ c := by
  have ht := checkRange_sound _ _ _ d h (Nat.zero_le _) (by omega)
  have hz : c % d = 0 := by
    simpa [checkMultiple, Nat.ne_of_gt hd, Nat.not_lt_of_ge hdb] using ht
  exact Nat.dvd_of_mod_eq_zero hz

private theorem multiple10 : ∀ d : ℕ, 0 < d → d ≤ 10 → d ∣ c10 :=
  multiple_sound (k := 4) (by decide) (by decide)

private theorem multiple100 : ∀ d : ℕ, 0 < d → d ≤ 100 → d ∣ c100 :=
  multiple_sound (k := 7) (by decide) (by decide)

set_option maxHeartbeats 0 in
private theorem multiple10000 : ∀ d : ℕ, 0 < d → d ≤ 10000 → d ∣ c10000 :=
  multiple_sound (k := 14) (by decide) (by decide)

-- Test successive candidates, starting at the bottom of the interval.
private def hits (c : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, p => Nat.gcd p c == 1 || hits c fuel (p + 1)

private theorem hits_sound (c k s : ℕ) (h : hits c k s = true) :
    ∃ p : ℕ, s ≤ p ∧ p < s + k ∧ Nat.gcd p c = 1 := by
  induction k generalizing s with
  | zero => simp [hits] at h
  | succ k ih =>
    simp only [hits, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with hg | ht
    · exact ⟨s, le_rfl, by omega, hg⟩
    · obtain ⟨p, hp, hpk, hg⟩ := ih (s + 1) ht
      exact ⟨p, by omega, by omega, hg⟩

private def cert (n : ℕ) : ℕ :=
  if n < 10 then c10 else if n < 100 then c100 else c10000

private def checkInterval (n : ℕ) : Bool :=
  if n < 4 ∨ n = 5 ∨ 10000 < n then true
  else hits (cert n) ((n + 1) / 2) (n ^ 2 + 1)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checkedIntervals : checkRange checkInterval 14 0 = true := by
  decide

private theorem prime_of_gcd_bound {p b c : ℕ} (hp : 2 ≤ p)
    (hb : p < (b + 1)^2) (hc : Nat.gcd p c = 1)
    (hm : ∀ d : ℕ, 0 < d → d ≤ b → d ∣ c) : p.Prime := by
  by_contra hn
  have hsq := Nat.minFac_sq_le_self (by omega : 0 < p) hn
  have hd : p.minFac ≤ b := by
    by_contra! hx
    have hpow : (b + 1)^2 ≤ p.minFac^2 := Nat.pow_le_pow_left (by omega) 2
    omega
  have hprime := Nat.minFac_prime (by omega : p ≠ 1)
  have hdvd := Nat.dvd_gcd (Nat.minFac_dvd p) (hm _ hprime.pos hd)
  rw [hc, Nat.dvd_one] at hdvd
  exact hprime.ne_one hdvd

private theorem interval_of_hits {n b c : ℕ} (hn : 1 ≤ n) (hnb : n ≤ b)
    (hm : ∀ d : ℕ, 0 < d → d ≤ b → d ∣ c)
    (h : hits c ((n + 1) / 2) (n^2 + 1) = true) :
    ∃ p : ℕ, p.Prime ∧ n^2 < p ∧ p ≤ n^2 + (n + 1) / 2 := by
  obtain ⟨p, hpl, hpr, hg⟩ := hits_sound _ _ _ h
  have hn2 := Nat.pow_le_pow_left hn 2
  have hnbs := Nat.pow_le_pow_left hnb 2
  have hb : p < (b + 1)^2 := by
    have he : (b + 1)^2 = b^2 + 2*b + 1 := by ring
    omega
  exact ⟨p, prime_of_gcd_bound (by omega) hb hg hm, by omega, by omega⟩

private theorem finiteIntervals (n : ℕ) (hn : 1 ≤ n) (hnmax : n ≤ 10000) (h5 : n ≠ 5) :
    ∃ p : ℕ, p.Prime ∧ n^2 < p ∧ p ≤ n^2 + (n + 1) / 2 := by
  by_cases hsmall : n < 4
  · interval_cases n
    · exact ⟨2, by decide, by decide, by decide⟩
    · exact ⟨5, by decide, by decide, by decide⟩
    · exact ⟨11, by decide, by decide, by decide⟩
  have hr := checkRange_sound checkInterval 14 0 n checkedIntervals (Nat.zero_le _) (by omega)
  have hh : hits (cert n) ((n + 1) / 2) (n^2 + 1) = true := by
    simpa [checkInterval, hsmall, h5, Nat.not_lt_of_ge hnmax] using hr
  by_cases h10 : n < 10
  · exact interval_of_hits hn (by omega) multiple10 (by simpa [cert, h10] using hh)
  by_cases h100 : n < 100
  · exact interval_of_hits hn (by omega) multiple100 (by simpa [cert, h10, h100] using hh)
  · exact interval_of_hits hn hnmax multiple10000 (by simpa [cert, h10, h100] using hh)

end OMA.Mse5154430Finite

theorem OMA.solution : OMA.R_mse_5154430_R2.H1 := OMA.Mse5154430Finite.finiteIntervals
