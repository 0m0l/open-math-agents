import OMAStatements.S_oeis_a060394
import Mathlib

namespace OMA.Aux060394

open OMA.S_oeis_a060394

lemma avoid (q : ℕ) (hq : q.Prime) : ∃ a : ℕ, ∀ k : ℕ, ¬ q ∣ k ^ 2 + k + a := by
  have hfact : Fact q.Prime := Fact.mk hq
  have hns : ¬ Function.Surjective (fun k : ZMod q => -(k ^ 2 + k)) := by
    intro hs
    have hinj := Finite.injective_iff_surjective.mpr hs
    have h : (0 : ZMod q) = -1 := by
      apply hinj
      show -((0 : ZMod q) ^ 2 + 0) = -((-1) ^ 2 + (-1))
      ring
    have h1 : (1 : ZMod q) = 0 := by linear_combination h
    exact one_ne_zero h1
  simp only [Function.Surjective, not_forall, not_exists] at hns
  obtain ⟨b, hb⟩ := hns
  refine ⟨b.val, fun k hk => ?_⟩
  have h1 : ((k ^ 2 + k + b.val : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hk
  push_cast at h1
  rw [ZMod.natCast_zmod_val] at h1
  exact hb (k : ZMod q) (by linear_combination -h1)

lemma exists_m (p : ℕ) (hp : p.Prime) : ∃ a, hasLeastPrimeDivisor a p := by
  choose! av hav using avoid
  have hs : ∀ i ∈ (Finset.range (p + 1)).filter Nat.Prime, (id i : ℕ) ≠ 0 := by
    intro i hi
    exact (Finset.mem_filter.mp hi).2.ne_zero
  have pp : Set.Pairwise (((Finset.range (p + 1)).filter Nat.Prime : Finset ℕ) : Set ℕ)
      (Function.onFun Nat.Coprime id) := by
    intro i hi j hj hij
    exact (Nat.coprime_primes (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2).mpr hij
  obtain ⟨a, ha⟩ := Nat.chineseRemainderOfFinset (fun q => if q = p then 0 else av q) id
    ((Finset.range (p + 1)).filter Nat.Prime) hs pp
  refine ⟨a, ⟨hp, p, ?_, ?_⟩, ?_⟩
  · have := hp.pos
    positivity
  · have h := ha p (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self p), hp⟩)
    simp only [if_true, id] at h
    have h2 : p ∣ a := (Nat.modEq_zero_iff_dvd).mp h
    exact Dvd.dvd.add (Dvd.dvd.add (Dvd.intro_left _ (by ring : p * p = p ^ 2)) dvd_rfl) h2
  · rintro q ⟨hq, k, -, hdvd⟩
    by_contra hlt
    rw [not_le] at hlt
    have hmem : q ∈ (Finset.range (p + 1)).filter Nat.Prime :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hq⟩
    have h := ha q hmem
    rw [if_neg (ne_of_lt hlt)] at h
    simp only [id] at h
    have h3 : k ^ 2 + k + av q ≡ 0 [MOD q] :=
      (Nat.ModEq.add_left (k ^ 2 + k) h).symm.trans ((Nat.modEq_zero_iff_dvd).mpr hdvd)
    exact hav q hq k ((Nat.modEq_zero_iff_dvd).mp h3)

lemma exists_isLeast (s : Set ℕ) (h : s.Nonempty) : ∃ m, IsLeast s m :=
  ⟨sInf s, Nat.sInf_mem h, fun _ hb => Nat.sInf_le hb⟩

lemma isTerm_iff (n k : ℕ) : isTerm n k ↔
    ∃ m : ℕ, IsLeast {a : ℕ | hasLeastPrimeDivisor a (Nat.nth Nat.Prime (n - 1))} m ∧
      IsLeast {j : ℕ | realizesDivisor m (Nat.nth Nat.Prime (n - 1)) j} k := Iff.rfl

end OMA.Aux060394

open OMA.S_oeis_a060394 OMA.Aux060394 in
theorem OMA.solution : type_of% @OMA.S_oeis_a060394.main := by
  intro n _
  have hp : (Nat.nth Nat.Prime (n - 1)).Prime := Nat.prime_nth_prime _
  obtain ⟨m, hm⟩ := exists_isLeast {a : ℕ | hasLeastPrimeDivisor a (Nat.nth Nat.Prime (n - 1))}
    (exists_m _ hp)
  have hm1 : hasLeastPrimeDivisor m (Nat.nth Nat.Prime (n - 1)) := hm.1
  obtain ⟨-, k0, hk0⟩ := hm1.1
  obtain ⟨k, hk⟩ := exists_isLeast {j : ℕ | realizesDivisor m (Nat.nth Nat.Prime (n - 1)) j}
    ⟨k0, hk0⟩
  refine ⟨k, (isTerm_iff n k).mpr ⟨m, hm, hk⟩, ?_⟩
  intro k' hk'
  obtain ⟨m', hm', hk''⟩ := (isTerm_iff n k').mp hk'
  have hmm : m' = m := hm'.unique hm
  subst hmm
  exact hk''.unique hk
