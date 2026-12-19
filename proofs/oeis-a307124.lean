import OMAStatements.S_oeis_a307124

open OMA.S_oeis_a307124

namespace OMA.P_oeis_a307124

abbrev Good (S : Finset ℕ) (c d : ℕ) : Prop :=
  ∀ p ∈ S, ¬ (d : ℤ) ≡ (c : ℤ) [ZMOD (p : ℤ)] ∧ ¬ (d : ℤ) ≡ -(c : ℤ) [ZMOD (p : ℤ)]

lemma good_congr (S : Finset ℕ) {c d c' d' : ℕ}
    (h : ∀ p ∈ S, c ≡ c' [MOD p] ∧ d ≡ d' [MOD p]) : Good S c d ↔ Good S c' d' := by
  refine forall₂_congr fun p hp => ?_
  obtain ⟨h1, h2⟩ := h p hp
  have h1' : (c : ℤ) ≡ c' [ZMOD p] := Int.natCast_modEq_iff.2 h1
  have h2' : (d : ℤ) ≡ d' [ZMOD p] := Int.natCast_modEq_iff.2 h2
  refine and_congr (not_congr ?_) (not_congr ?_)
  · exact ⟨fun e => h2'.symm.trans (e.trans h1'), fun e => h2'.trans (e.trans h1'.symm)⟩
  · exact ⟨fun e => h2'.symm.trans (e.trans h1'.neg),
      fun e => h2'.trans (e.trans h1'.neg.symm)⟩

def f (p : ℕ) : ℕ :=
  ((Finset.range p ×ˢ Finset.range p).filter (fun cd : ℕ × ℕ => Good {p} cd.1 cd.2)).card

lemma key (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    ((Finset.range (∏ p ∈ S, p) ×ˢ Finset.range (∏ p ∈ S, p)).filter
      (fun cd : ℕ × ℕ => Good S cd.1 cd.2)).card = ∏ p ∈ S, f p := by
  induction S using Finset.induction_on with
  | empty => simp [Good]
  | @insert q S hqS ih =>
    have hq : q.Prime := hS q (Finset.mem_insert_self q S)
    have hS' : ∀ p ∈ S, p.Prime := fun p hp => hS p (Finset.mem_insert_of_mem hp)
    rw [Finset.prod_insert hqS, Finset.prod_insert hqS, ← ih hS']
    unfold f
    rw [← Finset.card_product]
    set M := ∏ p ∈ S, p with hM
    have hMpos : 0 < M := Finset.prod_pos fun p hp => (hS' p hp).pos
    have hco : Nat.Coprime q M := Nat.Coprime.prod_right fun p hp =>
      (Nat.coprime_primes hq (hS' p hp)).2 (fun h => hqS (h ▸ hp))
    have hdvd : ∀ p ∈ S, p ∣ M := fun p hp => Finset.dvd_prod_of_mem _ hp
    apply Finset.card_bij (fun cd _ => ((cd.1 % q, cd.2 % q), (cd.1 % M, cd.2 % M)))
    · rintro ⟨c, d⟩ hcd
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hcd ⊢
      obtain ⟨-, hg⟩ := hcd
      refine ⟨⟨⟨Nat.mod_lt _ hq.pos, Nat.mod_lt _ hq.pos⟩, ?_⟩,
        ⟨Nat.mod_lt _ hMpos, Nat.mod_lt _ hMpos⟩, ?_⟩
      · refine (good_congr {q} (fun p hp => ?_)).2 (fun p hp => hg p ?_)
        · rw [Finset.mem_singleton.1 hp]
          exact ⟨(Nat.mod_modEq c q), (Nat.mod_modEq d q)⟩
        · rw [Finset.mem_singleton.1 hp]; exact Finset.mem_insert_self q S
      · refine (good_congr S (fun p hp => ?_)).2 (fun p hp => hg p (Finset.mem_insert_of_mem hp))
        exact ⟨Nat.ModEq.of_dvd (hdvd p hp) (Nat.mod_modEq c M),
          Nat.ModEq.of_dvd (hdvd p hp) (Nat.mod_modEq d M)⟩
    · rintro ⟨c, d⟩ hcd ⟨c', d'⟩ hcd' h
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Prod.mk.injEq] at hcd hcd' h
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
      have e1 : c ≡ c' [MOD q * M] := (Nat.modEq_and_modEq_iff_modEq_mul hco).1 ⟨h1, h3⟩
      have e2 : d ≡ d' [MOD q * M] := (Nat.modEq_and_modEq_iff_modEq_mul hco).1 ⟨h2, h4⟩
      rw [Prod.mk.injEq]
      exact ⟨e1.eq_of_lt_of_lt hcd.1.1 hcd'.1.1, e2.eq_of_lt_of_lt hcd.1.2 hcd'.1.2⟩
    · rintro ⟨⟨a, b⟩, ⟨a', b'⟩⟩ hab
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hab
      obtain ⟨⟨⟨ha, hb⟩, hg1⟩, ⟨ha', hb'⟩, hg2⟩ := hab
      have hc1 : (Nat.chineseRemainder hco a a' : ℕ) ≡ a [MOD q] :=
        (Nat.chineseRemainder hco a a').2.1
      have hc2 : (Nat.chineseRemainder hco a a' : ℕ) ≡ a' [MOD M] :=
        (Nat.chineseRemainder hco a a').2.2
      have hd1 : (Nat.chineseRemainder hco b b' : ℕ) ≡ b [MOD q] :=
        (Nat.chineseRemainder hco b b').2.1
      have hd2 : (Nat.chineseRemainder hco b b' : ℕ) ≡ b' [MOD M] :=
        (Nat.chineseRemainder hco b b').2.2
      refine ⟨((Nat.chineseRemainder hco a a' : ℕ), (Nat.chineseRemainder hco b b' : ℕ)), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        refine ⟨⟨Nat.chineseRemainder_lt_mul hco a a' hq.ne_zero hMpos.ne',
          Nat.chineseRemainder_lt_mul hco b b' hq.ne_zero hMpos.ne'⟩, ?_⟩
        intro p hp
        rcases Finset.mem_insert.1 hp with hpq | hp
        · subst hpq
          exact (good_congr {p} (fun r hr => by
            rw [Finset.mem_singleton.1 hr]; exact ⟨hc1, hd1⟩)).2 hg1 p
            (Finset.mem_singleton_self p)
        · exact (good_congr S (fun r hr => ⟨hc2.of_dvd (hdvd r hr),
            hd2.of_dvd (hdvd r hr)⟩)).2 hg2 p hp
      · simp only [Prod.mk.injEq]
        exact ⟨⟨Eq.trans hc1 (Nat.mod_eq_of_lt ha), Eq.trans hd1 (Nat.mod_eq_of_lt hb)⟩,
          Eq.trans hc2 (Nat.mod_eq_of_lt ha'), Eq.trans hd2 (Nat.mod_eq_of_lt hb')⟩

lemma f_two : f 2 = 2 := by
  unfold f
  decide

lemma f_odd (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) : f p = (p - 1) ^ 2 := by
  haveI := Fact.mk hp
  unfold f
  have step1 : ((Finset.range p ×ˢ Finset.range p).filter
      (fun cd : ℕ × ℕ => Good {p} cd.1 cd.2)).card
      = ((Finset.univ : Finset (ZMod p × ZMod p)).filter
          (fun x => x.2 ≠ x.1 ∧ x.2 ≠ -x.1)).card := by
    apply Finset.card_nbij' (fun cd => ((cd.1 : ZMod p), (cd.2 : ZMod p)))
      (fun x => (x.1.val, x.2.val))
    · rintro ⟨c, d⟩ hcd
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Good,
        Finset.mem_singleton, forall_eq] at hcd ⊢
      rw [← ZMod.intCast_eq_intCast_iff, ← ZMod.intCast_eq_intCast_iff] at hcd
      push_cast at hcd
      exact hcd.2
    · rintro ⟨x, y⟩ hxy
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Good,
        Finset.mem_singleton, forall_eq, Finset.mem_product, Finset.mem_range] at hxy ⊢
      refine ⟨⟨ZMod.val_lt x, ZMod.val_lt y⟩, ?_⟩
      rw [← ZMod.intCast_eq_intCast_iff, ← ZMod.intCast_eq_intCast_iff]
      push_cast
      simpa [ZMod.natCast_zmod_val] using hxy
    · rintro ⟨c, d⟩ hcd
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
        Finset.mem_range] at hcd
      simp only [Prod.mk.injEq, ZMod.val_natCast]
      exact ⟨Nat.mod_eq_of_lt hcd.1.1, Nat.mod_eq_of_lt hcd.1.2⟩
    · rintro ⟨x, y⟩ -
      simp [ZMod.natCast_zmod_val]
  have h2' : (2 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    have := Nat.le_of_dvd (by norm_num) h'
    have := hp.two_le
    omega
  have hh2 : (2 : ZMod p)⁻¹ * 2 = 1 := inv_mul_cancel₀ h2'
  set h := (2 : ZMod p)⁻¹ with hh
  have step2 : ((Finset.univ : Finset (ZMod p × ZMod p)).filter
      (fun x => x.2 ≠ x.1 ∧ x.2 ≠ -x.1)).card
      = ((Finset.univ : Finset (ZMod p × ZMod p)).filter
          (fun x => x.1 ≠ 0 ∧ x.2 ≠ 0)).card := by
    apply Finset.card_nbij' (fun x => (x.2 - x.1, x.2 + x.1))
      (fun u => (h * (u.2 - u.1), h * (u.1 + u.2)))
    · rintro ⟨c, d⟩ hcd
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hcd ⊢
      exact ⟨sub_ne_zero.2 hcd.1, fun e => hcd.2 (eq_neg_of_add_eq_zero_left e)⟩
    · rintro ⟨u, v⟩ huv
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at huv ⊢
      constructor
      · intro e
        apply huv.1
        linear_combination e - u * hh2
      · intro e
        apply huv.2
        linear_combination e - v * hh2
    · rintro ⟨c, d⟩ -
      simp only [Prod.mk.injEq]
      constructor
      · linear_combination c * hh2
      · linear_combination d * hh2
    · rintro ⟨u, v⟩ -
      simp only [Prod.mk.injEq]
      constructor
      · linear_combination u * hh2
      · linear_combination v * hh2
  have step3 : ((Finset.univ : Finset (ZMod p × ZMod p)).filter
      (fun x => x.1 ≠ 0 ∧ x.2 ≠ 0)).card = (p - 1) ^ 2 := by
    have e : ((Finset.univ : Finset (ZMod p × ZMod p)).filter (fun x => x.1 ≠ 0 ∧ x.2 ≠ 0))
        = ({0}ᶜ : Finset (ZMod p)) ×ˢ ({0}ᶜ : Finset (ZMod p)) := by
      ext x; simp
    rw [e, Finset.card_product, Finset.card_compl, Finset.card_singleton, ZMod.card, sq]
  rw [step1, step2, step3]

lemma mem_primes (n : ℕ) (hn : 1 ≤ n) (p : ℕ) :
    (p.Prime ∧ p ≤ Nat.nth Nat.Prime (n - 1)) ↔
      p ∈ (Finset.range n).image (Nat.nth Nat.Prime) := by
  have hsm : StrictMono (Nat.nth Nat.Prime) := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  simp only [Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨hp, hle⟩
    refine ⟨Nat.count Nat.Prime p, ?_, Nat.nth_count hp⟩
    rw [← Nat.nth_count hp] at hle
    have := hsm.le_iff_le.1 hle
    omega
  · rintro ⟨j, hj, rfl⟩
    exact ⟨Nat.prime_nth_prime j, hsm.monotone (by omega)⟩

lemma fix_modEq (M c : ℕ) : (if c = 0 then M else c) ≡ c [MOD M] := by
  split_ifs with h
  · subst h; simp [Nat.ModEq]
  · exact Nat.ModEq.refl c

end OMA.P_oeis_a307124

open OMA.P_oeis_a307124
theorem OMA.solution : type_of% @OMA.S_oeis_a307124.main := by
  intro n hn
  set S := (Finset.range n).image (Nat.nth Nat.Prime) with hSdef
  have hsm : StrictMono (Nat.nth Nat.Prime) := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hSp : ∀ p ∈ S, p.Prime := fun p hp => ((mem_primes n hn p).2 hp).1
  have hM : primorialFirst n = ∏ p ∈ S, p := by
    rw [primorialFirst, Finset.prod_image (fun x _ y _ h => hsm.injective h)]
  have hgood : ∀ c d, GoodPair n c d ↔ Good S c d := by
    intro c d
    unfold GoodPair Good
    constructor
    · intro h p hp
      exact h p ((mem_primes n hn p).2 hp).1 ((mem_primes n hn p).2 hp).2
    · intro h p hp hle
      exact h p ((mem_primes n hn p).1 ⟨hp, hle⟩)
  have hMpos : 0 < ∏ p ∈ S, p := Finset.prod_pos fun p hp => (hSp p hp).pos
  have hdvd : ∀ p ∈ S, p ∣ ∏ p ∈ S, p := fun p hp => Finset.dvd_prod_of_mem _ hp
  symm
  calc _ = ((Finset.range (∏ p ∈ S, p) ×ˢ Finset.range (∏ p ∈ S, p)).filter
        (fun cd : ℕ × ℕ => Good S cd.1 cd.2)).card := by
        rw [hM]
        set M := ∏ p ∈ S, p with hMdef
        apply Finset.card_nbij' (fun cd => (cd.1 % M, cd.2 % M))
          (fun cd => (if cd.1 = 0 then M else cd.1, if cd.2 = 0 then M else cd.2))
        · rintro ⟨c, d⟩ hcd
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
            Finset.mem_range] at hcd ⊢
          refine ⟨⟨Nat.mod_lt _ hMpos, Nat.mod_lt _ hMpos⟩, ?_⟩
          refine (good_congr S (fun p hp => ?_)).2 ((hgood c d).1 hcd.2)
          exact ⟨Nat.ModEq.of_dvd (hdvd p hp) (Nat.mod_modEq c M),
            Nat.ModEq.of_dvd (hdvd p hp) (Nat.mod_modEq d M)⟩
        · rintro ⟨c, d⟩ hcd
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
            Finset.mem_range] at hcd ⊢
          refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
          · split_ifs <;> omega
          · split_ifs <;> omega
          · split_ifs <;> omega
          · split_ifs <;> omega
          · refine (hgood _ _).2 ((good_congr S (fun p hp => ?_)).2 hcd.2)
            exact ⟨Nat.ModEq.of_dvd (hdvd p hp) (fix_modEq M c),
              Nat.ModEq.of_dvd (hdvd p hp) (fix_modEq M d)⟩
        · rintro ⟨c, d⟩ hcd
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hcd
          simp only [Prod.mk.injEq]
          constructor
          · rcases Nat.lt_or_eq_of_le hcd.1.1.2 with h | h
            · rw [Nat.mod_eq_of_lt h, if_neg (by omega)]
            · rw [h, Nat.mod_self, if_pos rfl]
          · rcases Nat.lt_or_eq_of_le hcd.1.2.2 with h | h
            · rw [Nat.mod_eq_of_lt h, if_neg (by omega)]
            · rw [h, Nat.mod_self, if_pos rfl]
        · rintro ⟨c, d⟩ hcd
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
            Finset.mem_range] at hcd
          simp only [Prod.mk.injEq]
          constructor
          · split_ifs with h
            · rw [h, Nat.mod_self]
            · exact Nat.mod_eq_of_lt hcd.1.1
          · split_ifs with h
            · rw [h, Nat.mod_self]
            · exact Nat.mod_eq_of_lt hcd.1.2
    _ = a n := by
        rw [key S hSp, Finset.prod_image (fun x _ y _ h => hsm.injective h)]
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        unfold a
        rw [Finset.prod_range_succ', Finset.prod_range_succ', Nat.nth_prime_zero_eq_two, f_two]
        have hodd : ∀ j ∈ Finset.range m,
            f (Nat.nth Nat.Prime (j + 1)) = (Nat.nth Nat.Prime (j + 1) - 1) ^ 2 := by
          intro j _
          refine f_odd _ (Nat.prime_nth_prime _) ?_
          intro h
          have := hsm (Nat.succ_pos j)
          rw [h, Nat.nth_prime_zero_eq_two] at this
          omega
        rw [Finset.prod_congr rfl hodd, mul_pow, Finset.prod_pow]
        ring
