import OMAStatements.S_mse_447334
open OMA.S_mse_447334

lemma mse447334_crt_above {ι : Type*} (t : Finset ι) (q r : ι → ℕ)
    (hq : ∀ i ∈ t, 0 < q i)
    (hc : (↑t : Set ι).Pairwise (Function.onFun Nat.Coprime q)) (B : ℕ) :
    ∃ x ≥ B, ∀ i ∈ t, x ≡ r i [MOD q i] := by
  obtain ⟨x, hx⟩ :=
    Nat.chineseRemainderOfFinset r q t (fun i hi => (hq i hi).ne') hc
  let M := t.prod q
  have hM : 0 < M := Finset.prod_pos hq
  refine ⟨x + B * M, (Nat.le_mul_of_pos_right B hM).trans (Nat.le_add_left _ _), ?_⟩
  intro i hi
  have hd : q i ∣ M := Finset.dvd_prod_of_mem q hi
  have hz : B * M ≡ 0 [MOD q i] :=
    Nat.modEq_zero_iff_dvd.mpr (hd.trans (Nat.dvd_mul_left M B))
  simpa only [add_zero] using (hx i hi).add hz

theorem OMA.solution : type_of% @OMA.S_mse_447334.main := by
  classical
  intro C N
  let primeInfinite : Infinite {p : ℕ // Nat.Prime p} := Nat.infinite_setOfPred_prime.to_subtype
  let e := Infinite.natEmbedding {p : ℕ // Nat.Prime p}
  let q : ℕ × ℕ → ℕ := fun i => (e (Nat.pairEquiv i)).val
  have hprime (i : ℕ × ℕ) : (q i).Prime := (e (Nat.pairEquiv i)).property
  have hqinj : Function.Injective q := by
    intro i j hij
    exact Nat.pairEquiv.injective (e.injective (Subtype.ext hij))
  let t := (Finset.range (C + 1)).product (Finset.range (C + 1))
  have hpos : ∀ i ∈ t, 0 < q i := fun i _ => (hprime i).pos
  have hc : (↑t : Set (ℕ × ℕ)).Pairwise (Function.onFun Nat.Coprime q) := by
    intro i hi j hj hij
    exact (hprime i).coprime_iff_not_dvd.mpr
      (fun hd => hij (hqinj ((Nat.prime_dvd_prime_iff_eq (hprime i) (hprime j)).mp hd)))
  obtain ⟨n, hn, hleft⟩ := mse447334_crt_above t q Prod.fst hpos hc (N + 1)
  obtain ⟨n', hnn', hright⟩ := mse447334_crt_above t q Prod.snd hpos hc n
  refine ⟨n, by omega, ?_⟩
  have hgood : Good n n := by
    intro m hm
    refine ⟨1, m, by decide, ?_, ?_, ?_, ?_, le_rfl, by simp⟩ <;> omega
  have hmin : Good n (d n) :=
    Nat.sInf_mem (s := {a : ℕ | Good n a}) ⟨n, hgood⟩
  by_contra! hle
  obtain ⟨p, p', _, _, hp, hpn, hp', hpn', hcop⟩ := hmin n' hnn'
  let k : ℕ × ℕ := (n - p, n' - p')
  have hk : k ∈ t := by
    apply Finset.mem_product.mpr
    constructor
    · apply Finset.mem_range.mpr
      change n - p < C + 1
      omega
    · apply Finset.mem_range.mpr
      change n' - p' < C + 1
      omega
  have hd₁ : q k ∣ p := by
    have hd := (Nat.modEq_iff_dvd' (Nat.sub_le n p)).mp (hleft k hk).symm
    simpa only [Nat.sub_sub_self hpn, k] using hd
  have hd₂ : q k ∣ p' := by
    have hd := (Nat.modEq_iff_dvd' (Nat.sub_le n' p')).mp (hright k hk).symm
    simpa only [Nat.sub_sub_self hpn', k] using hd
  exact (hprime k).not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hd₁ hd₂)
