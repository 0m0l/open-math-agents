import OMAStatements.S_oeis_a036845

-- Reduction oeis-a036845.R1 of A036845: a(n) = min_{k} {T(n,k)} where T(n,k) is the "phi/sigma tug-of-war sequence with seed n" defined by T(n,1) = phi(n), T(n,2) = sigma
-- Credit: @chenran818
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a036845_R1

open OMA.S_oeis_a036845 Filter Finset

/-- Every injective backward orbit on positive even states eventually increases at each
    step. This excludes backward rays with infinitely many order reversals. -/
def H1 : Prop :=
  ∀ g : ℕ→ℕ, Function.Injective g → (∀ k, 0<g k ∧ Even (g k)) →
    (∀ k, Nat.totient (sigma (g (k+1)))=g k) →
    ∃ N : ℕ, ∀ k≥N, g k<g (k+1)

/-- No infinite strictly increasing inverse orbit on positive even states. -/
def H2 : Prop :=
  ¬∃ g : ℕ→ℕ, StrictMono g ∧ (∀ k, 0<g k ∧ Even (g k)) ∧
    ∀ k, Nat.totient (sigma (g (k+1)))=g k

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a036845.main := by
  intro h1 h2
  have phi_square (n : ℕ) :
      n ≤ 2 * (Nat.totient n)^2 ∧ (n%2=1 → n≤(Nat.totient n)^2) := by
    induction n using Nat.recOnPosPrimePosCoprime with
    | zero => simp
    | one => simp
    | prime_pow p k hp hk =>
      obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
      rw [Nat.totient_prime_pow_succ hp]
      have hpow : 1 ≤ p^j := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ hp.ne_zero)
      by_cases hp2 : p=2
      · subst p
        constructor
        · rw [pow_succ]
          simp only [Nat.reduceSubDiff, mul_one]
          nlinarith
        · intro h
          rw [pow_succ] at h
          omega
      · have hp3 : 3 ≤ p := by have := hp.two_le; omega
        have hpp : p ≤ (p-1)^2 := by
          have he : p-1+1=p := by omega
          nlinarith
        have hmul : p^j*p ≤ (p^j*(p-1))^2 := by
          calc
            p^j*p ≤ p^j*(p-1)^2 := Nat.mul_le_mul_left _ hpp
            _ ≤ (p^j*(p-1))^2 := by
              rw [mul_pow]
              have h : p^j ≤ (p^j)^2 := by nlinarith
              exact Nat.mul_le_mul_right _ h
        rw [pow_succ]
        exact ⟨by omega,fun _ => hmul⟩
    | coprime a b ha hb hc ha' hb' =>
      rw [Nat.totient_mul hc,mul_pow]
      have hodd : a%2=1 ∨ b%2=1 := by
        by_contra! h
        have hd1 : 2 ∣ a := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
        have hd2 : 2 ∣ b := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
        have hd := Nat.dvd_gcd hd1 hd2
        rw [hc.gcd_eq_one] at hd
        norm_num at hd
      constructor
      · rcases hodd with h | h
        · have hmul := Nat.mul_le_mul (ha'.2 h) hb'.1
          nlinarith
        · have hmul := Nat.mul_le_mul ha'.1 (hb'.2 h)
          nlinarith
      · intro h
        rw [Nat.mul_mod a b 2] at h
        have haa : a%2=1 := by
          by_contra! h'
          have he : a%2=0 := by omega
          simp [he] at h
        have hbb : b%2=1 := by
          by_contra! h'
          have he : b%2=0 := by omega
          simp [he] at h
        exact Nat.mul_le_mul (ha'.2 haa) (hb'.2 hbb)

  let F (n : ℕ) : ℕ := Nat.totient (sigma n)
  have sigma_ge (n : ℕ) : n ≤ sigma n := by
    by_cases hn : n=0
    · subst n; simp [sigma]
    · unfold sigma
      exact Finset.single_le_sum (f:=fun d : ℕ => d) (fun _ _ => Nat.zero_le _) (Nat.mem_divisors.mpr ⟨dvd_rfl,hn⟩)
  have T_even_succ (n j : ℕ) : T n (2*j+2) = sigma (T n (2*j+1)) := by
    rw [show 2*j+2=2*j+1+1 by omega,T]
    have h : ¬Even (2*j+1) := by simpa using (show ¬Even (2*j+1) by omega)
    rw [if_neg h]
  have T_odd_succ (n j : ℕ) : T n (2*j+1)=Nat.totient (T n (2*j)) := by
    rw [T,if_pos (show Even (2*j) from ⟨j,by ring⟩)]
  have T_odd (n j : ℕ) : T n (2*j+1)=F^[j] (Nat.totient n) := by
    induction j with
    | zero => simp [T]
    | succ j ih =>
      rw [T_odd_succ,show 2*(j+1)=2*j+2 by omega,T_even_succ,ih,Function.iterate_succ_apply']
  have min_iff (n B : ℕ) : a n ≤ B ↔ ∃ j : ℕ, F^[j] (Nat.totient n) ≤ B := by
    constructor
    · intro h
      have hs : {t : ℕ | ∃ k, 1≤k ∧ T n k=t}.Nonempty := ⟨T n 1,1,by omega,rfl⟩
      obtain ⟨k,hk,hk'⟩ := Nat.sInf_mem hs
      change T n k = a n at hk'
      have ht : T n k ≤ B := by rw [hk']; exact h
      rcases Nat.even_or_odd k with he|ho
      · obtain ⟨j,hj⟩ := he
        have hj1 : 0<j := by omega
        obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj1.ne'
        have hk2 : k=2*l+2 := by omega
        rw [hk2,T_even_succ] at ht
        exact ⟨l,by rw [←T_odd]; exact (sigma_ge _).trans ht⟩
      · obtain ⟨j,hj⟩ := ho
        refine ⟨j,?_⟩
        rw [←T_odd,←hj]
        exact ht
    · rintro ⟨j,hj⟩
      apply le_trans (Nat.sInf_le (show T n (2*j+1) ∈ {t : ℕ | ∃ k,1≤k ∧ T n k=t} from ⟨_,by omega,rfl⟩))
      rw [T_odd]
      exact hj

  have phi_fiber (t : ℕ) : ({n : ℕ | Nat.totient n=t} : Set ℕ).Finite := by
    apply (Set.finite_Iic (2*t^2)).subset
    intro n hn
    have h := (phi_square n).1
    change Nat.totient n=t at hn
    rwa [hn] at h
  have F_fiber (t : ℕ) : ({n : ℕ | F n=t} : Set ℕ).Finite := by
    apply (Set.finite_Iic (2*t^2)).subset
    intro n hn
    have h := (sigma_ge n).trans (phi_square (sigma n)).1
    change Nat.totient (sigma n)=t at hn
    rwa [hn] at h

  let basin (f : ℕ→ℕ) (t : ℕ) : Set ℕ := {n | ∃ k, f^[k] n=t}
  let level (f : ℕ→ℕ) (t i : ℕ) : Set ℕ :=
    {n | f^[i] n=t ∧ ∀ j < i, f^[j] n≠t}
  have level_project (f : ℕ→ℕ) (t i j : ℕ) (hij : i≤j) {n : ℕ}
      (hn : n∈level f t j) : f^[j-i] n∈level f t i := by
    refine ⟨?_,?_⟩
    · rw [←Function.iterate_add_apply,show i+(j-i)=j by omega]
      exact hn.1
    · intro k hk
      rw [←Function.iterate_add_apply]
      exact hn.2 _ (by omega)
  have level_finite (f : ℕ→ℕ) (hf : ∀ t, ({n : ℕ | f n=t}:Set ℕ).Finite)
      (t i : ℕ) : (level f t i).Finite := by
    have hfin (i : ℕ) : ({n : ℕ | f^[i] n=t}:Set ℕ).Finite := by
      induction i with
      | zero => simpa using Set.finite_singleton t
      | succ i ih =>
        have hpre := Set.Finite.preimage' (f:=f) ih (fun y _ => hf y)
        simpa only [Set.preimage_setOf_eq,Function.iterate_succ_apply] using hpre
    exact (hfin i).subset fun _ h => h.1
  have basin_levels (f : ℕ→ℕ) (t : ℕ) : basin f t = ⋃ i,level f t i := by
    ext n
    constructor
    · intro hn
      let i := Nat.find hn
      exact Set.mem_iUnion.mpr ⟨i,Nat.find_spec hn,fun j hj => Nat.find_min hn hj⟩
    · intro hn
      obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hn
      exact ⟨i,hi.1⟩
  have basin_infinite_ray (f : ℕ→ℕ) (hf : ∀ t, ({n : ℕ | f n=t}:Set ℕ).Finite)
      (t : ℕ) (h : (basin f t).Infinite) :
      ∃ g : ℕ→ℕ, Function.Injective g ∧ g 0=t ∧ ∀ i, f (g (i+1))=g i := by
    classical
    have hnon (i : ℕ) : (level f t i).Nonempty := by
      have hfin : (⋃ j ∈ Set.Iio i, level f t j).Finite :=
        (Set.finite_Iio i).biUnion (fun j _ => level_finite f hf t j)
      obtain ⟨n,hn,hnout⟩ := h.exists_notMem_finset (hfin.toFinset)
      have hnb : n∈basin f t := hn
      let k := Nat.find hnb
      have hk : n∈level f t k := ⟨Nat.find_spec hnb,fun j hj => Nat.find_min hnb hj⟩
      have hik : i≤k := by
        by_contra! hi
        apply hnout
        rw [hfin.mem_toFinset]
        exact Set.mem_iUnion.mpr ⟨k,Set.mem_iUnion.mpr ⟨hi,hk⟩⟩
      exact ⟨_,level_project f t i k hik hk⟩
    let α (i : ℕ) := {n // n∈level f t i}
    letI : Finite (α 0) := (level_finite f hf t 0).to_subtype
    letI (i : ℕ) : Nonempty (α i) := ⟨(hnon i).some,(hnon i).some_mem⟩
    let π {i j : ℕ} (hij : i≤j) (n : α j) : α i :=
      ⟨f^[j-i] n.val,level_project f t i j hij n.property⟩
    have hπ0 ⦃i : ℕ⦄ (n : α i) : π (le_refl i) n=n := by ext; simp [π]
    have hπtrans ⦃i j k : ℕ⦄ (hij : i≤j) (hjk : j≤k) (n : α k) :
        π hij (π hjk n)=π (hij.trans hjk) n := by
      ext
      simp only [π,←Function.iterate_add_apply]
      congr 2
      omega
    have hπfin (i : ℕ) (n : α i) : ({b : α (i+1) | π (Nat.le_add_right i 1) b=n}:Set (α (i+1))).Finite :=
      by
        letI : Finite (α (i+1)) := (level_finite f hf t (i+1)).to_subtype
        exact Set.toFinite _
    obtain ⟨g,hg⟩ := exists_seq_forall_proj_of_forall_finite π hπ0 hπtrans hπfin
    refine ⟨fun i => (g i).val,?_ ,?_,?_⟩
    · intro i j he
      change (g i).val = (g j).val at he
      rcases lt_trichotomy i j with hlt|rfl|hgt
      · exact ((g j).property.2 i hlt (by rw [←he]; exact (g i).property.1)).elim
      · rfl
      · exact ((g i).property.2 j hgt (by rw [he]; exact (g j).property.1)).elim
    · simpa using (g 0).property.1
    · intro i
      have hh := congrArg Subtype.val (hg (Nat.le_succ i))
      simpa [π,show i+1-i=1 by omega] using hh

  have tendsto_of_no_ray
      (hno : ¬∃ g : ℕ→ℕ, Function.Injective g ∧ ∀ i, F (g (i+1))=g i) :
      Tendsto a atTop atTop := by
    have hb (t : ℕ) : (basin F t).Finite := by
      by_contra! h
      obtain ⟨g,hg,_,hfg⟩ := basin_infinite_ray F F_fiber t h
      exact hno ⟨g,hg,hfg⟩
    have hsub (B : ℕ) : ({n : ℕ | a n≤B}:Set ℕ).Finite := by
      have hfin : (⋃ t ∈ Set.Iic B, basin F t).Finite :=
        (Set.finite_Iic B).biUnion (fun t _ => hb t)
      have hpre := Set.Finite.preimage' (f:=Nat.totient) hfin (fun t _ => phi_fiber t)
      apply hpre.subset
      intro n hn
      obtain ⟨j,hj⟩ := (min_iff n B).mp hn
      exact Set.mem_iUnion.mpr ⟨F^[j] (Nat.totient n),Set.mem_iUnion.mpr ⟨hj,j,rfl⟩⟩
    apply Filter.tendsto_atTop.2
    intro B
    obtain ⟨N,hN⟩ := (hsub B).bddAbove
    exact Filter.eventually_atTop.2 ⟨N+1,fun n hn => by
      by_contra! h
      have hh := hN (show n∈{n : ℕ | a n≤B} from h.le)
      omega⟩

  have phi_state (n : ℕ) : Even (Nat.totient n) ∨ Nat.totient n=1 := by
    by_cases h : 2<n
    · exact Or.inl (Nat.totient_even h)
    · interval_cases n <;> decide
  apply tendsto_of_no_ray
  rintro ⟨g,hg,hF⟩
  obtain ⟨K,hK⟩ := Filter.eventually_atTop.1 (Filter.tendsto_atTop.1 hg.nat_tendsto_atTop 2)
  let s (k : ℕ) := g (K+k)
  have hsi : Function.Injective s := by
    intro i j h
    have := hg h
    omega
  have hs (k : ℕ) : 0<s k ∧ Even (s k) := by
    have hge := hK (K+k) (by omega)
    have hstate := phi_state (sigma (g (K+k+1)))
    change Even (F (g (K+k+1))) ∨ F (g (K+k+1))=1 at hstate
    rw [hF] at hstate
    exact ⟨by dsimp [s]; omega,hstate.resolve_right (by omega)⟩
  have hsf (k : ℕ) : F (s (k+1))=s k := by simpa [s,add_assoc] using hF (K+k)
  obtain ⟨L,hL⟩ := h1 s hsi hs hsf
  let r (k : ℕ) := s (L+k)
  have hmono : StrictMono r := strictMono_nat_of_lt_succ (fun k => by
    simpa [r,add_assoc] using hL (L+k) (by omega))
  exact h2 ⟨r,hmono,fun k => hs _,fun k => by simpa [r,add_assoc] using hsf (L+k)⟩

end OMA.R_oeis_a036845_R1
