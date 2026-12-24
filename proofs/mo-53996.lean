import OMAStatements.S_mo_53996
import Mathlib

namespace PairingProof

private theorem squareOrder {N : ℕ} [NeZero N] (H : Type*) [AddCommGroup H] [Finite H]
    (B : H →+ H →+ ZMod N) (alt : ∀ x, B x x = 0)
    (nd : ∀ x, (∀ y, B x y = 0) → x = 0) : IsSquare (Nat.card H) := by
  classical
  revert B
  revert ‹AddCommGroup H› ‹Finite H›
  induction H using WellFounded.induction (measure (fun G : Type _ => Nat.card G)).wf with
  | h H ih =>
    intro _ _ B alt nd
    have skew (u v : H) : B u v = -B v u := by
      apply eq_neg_of_add_eq_zero_left
      simpa only [map_add, AddMonoidHom.add_apply, alt, zero_add, add_zero, add_comm] using
        alt (u + v)
    obtain ⟨x, hx⟩ := Finite.exists_max (fun t : H => Nat.card (B t).range)
    by_cases hz : ∀ t, B x t = 0
    · have hzero (u : H) : u = 0 := by
        have hle : (B x).range ≤ (B u).range := by
          rintro _ ⟨v, rfl⟩
          rw [hz]
          exact zero_mem _
        have he := AddSubgroup.eq_of_le_of_card_ge hle (hx u)
        apply nd
        intro v
        have hv : B u v ∈ (B x).range := by rw [he]; exact ⟨v, rfl⟩
        obtain ⟨w, hw⟩ := hv
        exact hw.symm.trans (hz w)
      have : Subsingleton H := ⟨fun a b => (hzero a).trans (hzero b).symm⟩
      rw [Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, inferInstance⟩]
      exact ⟨1, rfl⟩
    obtain ⟨g, hg⟩ := IsAddCyclic.exists_generator (α := (B x).range)
    obtain ⟨y, hy⟩ := g.property
    have gen (a : (B x).range) : ∃ n : ℤ, n • B x y = a.val := by
      obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp (hg a)
      rw [hy]
      exact ⟨n, congrArg Subtype.val hn⟩
    have hle : (B x).range ≤ (B y).range := by
      intro a ha
      obtain ⟨n, hn⟩ := gen ⟨a, ha⟩
      exact ⟨(-n) • x, by rw [map_zsmul, skew y x, neg_smul, smul_neg, neg_neg]; exact hn⟩
    have he := AddSubgroup.eq_of_le_of_card_ge hle (hx y)
    let f := (B x).rangeRestrict.prod (B y).rangeRestrict
    have lift (p : (B x).range × (B y).range) :
        ∃ n m : ℤ, f (n • y + m • x) = p := by
      obtain ⟨n, hn⟩ := gen p.1
      obtain ⟨m, hm⟩ := gen ⟨p.2.val, (le_of_eq he.symm : (B y).range ≤ (B x).range) p.2.property⟩
      refine ⟨n, -m, Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)⟩
      · change B x _ = p.1.val
        rw [map_add, map_zsmul, map_zsmul, alt, smul_zero, add_zero, hn]
      · change B y _ = p.2.val
        rw [map_add, map_zsmul, map_zsmul, alt, smul_zero, zero_add, skew y x,
          neg_smul, smul_neg, neg_neg]
        exact hm
    have surj : Function.Surjective f := by
      intro p
      obtain ⟨n,m,h⟩ := lift p
      exact ⟨_, h⟩
    have smaller : Nat.card f.ker < Nat.card H := by
      by_contra! h
      have ht : f.ker = ⊤ := AddSubgroup.eq_of_le_of_card_ge le_top
        (by rw [AddSubgroup.card_top]; exact h)
      apply hz
      intro t
      have ht' : f t = 0 := AddMonoidHom.mem_ker.mp (by rw [ht]; trivial)
      exact congrArg (fun p => p.1.val) ht'
    let C := (B.comp f.ker.subtype).compl₂ f.ker.subtype
    have hc : IsSquare (Nat.card f.ker) := by
      apply ih f.ker smaller C (fun z => alt z)
      intro z h
      apply Subtype.ext
      apply nd
      intro t
      have hz' : f z = 0 := z.property
      have zx : B x z = 0 := congrArg (fun p => p.1.val) hz'
      have zy : B y z = 0 := congrArg (fun p => p.2.val) hz'
      obtain ⟨n,m,hl⟩ := lift (f t)
      have ht : t - (n • y + m • x) ∈ f.ker := by
        rw [AddMonoidHom.mem_ker, map_sub, hl, sub_self]
      have hh : B z.val (t - (n • y + m • x)) = 0 := h ⟨_, ht⟩
      simpa only [map_sub, map_add, map_zsmul, skew z.val y, skew z.val x, zx, zy,
        neg_zero, smul_zero, add_zero, sub_zero] using hh
    rw [← f.ker.card_mul_index, AddSubgroup.index_ker, AddMonoidHom.range_eq_top.mpr surj,
      AddSubgroup.card_top, Nat.card_prod]
    apply hc.mul
    rw [he]
    exact ⟨_, rfl⟩

end PairingProof

theorem OMA.solution : type_of% @OMA.S_mo_53996.main := by
  constructor
  · intro H _ _ N _ _ B alt nd
    rw [← Nat.card_eq_fintype_card]
    exact PairingProof.squareOrder H B alt nd
  · intro N d hN hd h
    obtain ⟨k, m, hk, hm, he, hs⟩ := Nat.sq_mul_squarefree_of_pos hN
    refine ⟨k, m, hk, hm, ?_, he.symm.trans (mul_comm _ _)⟩
    have hd' : 2 * d ≠ 0 := by omega
    apply (Nat.factorization_le_iff_dvd hk.ne' hd').mp
    intro p
    by_cases hp : p.Prime
    · by_cases hpk : p ∣ k
      · have hk1 := Nat.factorization_eq_one_of_squarefree hs hp hpk
        rw [hk1]
        apply hp.factorization_pos_of_dvd hd'
        by_contra hn
        have h2 : p ≠ 2 := fun e => hn (e.symm ▸ dvd_mul_right 2 d)
        obtain ⟨a, ha⟩ := h p hp h2 (fun hpd => hn (dvd_mul_of_dvd_right hpd 2))
        have hv := congrArg (fun t : ℕ => t.factorization p) ha
        rw [← pow_two] at hv
        simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
          hp.factorization_self, mul_one] at hv
        rw [← he, Nat.factorization_mul (pow_ne_zero 2 hm.ne') hk.ne',
          Finsupp.add_apply, hk1, Nat.factorization_pow, Finsupp.smul_apply,
          smul_eq_mul] at hv
        omega
      · rw [Nat.factorization_eq_zero_of_not_dvd hpk]
        exact Nat.zero_le _
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
      exact Nat.zero_le _
