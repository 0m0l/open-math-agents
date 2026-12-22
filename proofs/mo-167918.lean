import OMAStatements.S_mo_167918

namespace OMA.S_mo_167918

-- ============================================================================
-- Section 1: Concrete 2-adic integers `Z2` as inverse limit of `Fin (2 ^ n)`
-- ============================================================================

private abbrev Ambient := ∀ n : ℕ, Fin (2 ^ n)

private def IsCompat (f : Ambient) : Prop :=
  ∀ n : ℕ, (f (n + 1)).val % 2 ^ n = (f n).val

private abbrev Z2 := { f : Ambient // IsCompat f }

private lemma two_pow_pos (n : ℕ) : 0 < 2 ^ n := Nat.pow_pos (by decide)

private lemma mod_two_pow_of_le {a m n : ℕ} (h : m ≤ n) :
    (a % 2 ^ n) % 2 ^ m = a % 2 ^ m :=
  Nat.mod_mod_of_dvd a (Nat.pow_dvd_pow 2 h)

private lemma z2_compat_le (x : Z2) {m n : ℕ} (h : m ≤ n) :
    (x.1 n).val % 2 ^ m = (x.1 m).val := by
  induction h with
  | refl => exact Nat.mod_eq_of_lt (x.1 m).isLt
  | @step k hmk ih =>
    rw [← ih, ← x.2 k, mod_two_pow_of_le hmk]

private def z2Zero : Z2 :=
  ⟨fun n => ⟨0, two_pow_pos n⟩, fun _ => Nat.zero_mod _⟩

private def z2One : Z2 :=
  ⟨fun n => ⟨1 % 2 ^ n, Nat.mod_lt _ (two_pow_pos n)⟩,
   fun n => mod_two_pow_of_le (Nat.le_succ n)⟩

private def z2Add (x y : Z2) : Z2 :=
  ⟨fun n => ⟨((x.1 n).val + (y.1 n).val) % 2 ^ n, Nat.mod_lt _ (two_pow_pos n)⟩,
   fun n => by
     dsimp only
     rw [mod_two_pow_of_le (Nat.le_succ n), Nat.add_mod, x.2 n, y.2 n]⟩

private def z2Neg (x : Z2) : Z2 :=
  ⟨fun n => ⟨(2 ^ n - (x.1 n).val) % 2 ^ n, Nat.mod_lt _ (two_pow_pos n)⟩,
   fun n => by
     dsimp only
     rw [mod_two_pow_of_le (Nat.le_succ n)]
     have hle1 : (x.1 (n + 1)).val ≤ 2 ^ (n + 1) := Nat.le_of_lt (x.1 (n + 1)).isLt
     have hle0 : (x.1 n).val ≤ 2 ^ n := Nat.le_of_lt (x.1 n).isLt
     have hdiv : 2 ^ n ∣ 2 ^ (n + 1) := Nat.pow_dvd_pow 2 (Nat.le_succ n)
     -- (2^(n+1) - x_{n+1}) + x_{n+1} ≡ 0 ≡ (2^n - x_n) + x_n (mod 2^n)
     have h1 : ((2 ^ (n + 1) - (x.1 (n + 1)).val) + (x.1 (n + 1)).val) % 2 ^ n = 0 := by
       rw [Nat.sub_add_cancel hle1]; exact Nat.mod_eq_zero_of_dvd hdiv
     have h2 : ((2 ^ n - (x.1 n).val) + (x.1 n).val) % 2 ^ n = 0 := by
       rw [Nat.sub_add_cancel hle0, Nat.mod_self]
     rw [Nat.add_mod, x.2 n] at h1
     rw [Nat.add_mod, Nat.mod_eq_of_lt (x.1 n).isLt] at h2
     have hmod1 : (2 ^ (n + 1) - (x.1 (n + 1)).val) % 2 ^ n < 2 ^ n := Nat.mod_lt _ (two_pow_pos n)
     have hmod2 : (2 ^ n - (x.1 n).val) % 2 ^ n < 2 ^ n := Nat.mod_lt _ (two_pow_pos n)
     have hxlt : (x.1 n).val < 2 ^ n := (x.1 n).isLt
     by_cases hx0 : (x.1 n).val = 0
     · rw [hx0, Nat.add_zero, Nat.mod_eq_of_lt hmod1] at h1
       rw [hx0, Nat.sub_zero, Nat.mod_self]
       exact h1
     · have hsum1 : (2 ^ (n + 1) - (x.1 (n + 1)).val) % 2 ^ n + (x.1 n).val = 2 ^ n := by
         by_contra hne
         by_cases hlt1 : (2 ^ (n + 1) - (x.1 (n + 1)).val) % 2 ^ n + (x.1 n).val < 2 ^ n
         · rw [Nat.mod_eq_of_lt hlt1] at h1; omega
         · have hsub : ((2 ^ (n + 1) - (x.1 (n + 1)).val) % 2 ^ n + (x.1 n).val) % 2 ^ n =
               (2 ^ (n + 1) - (x.1 (n + 1)).val) % 2 ^ n + (x.1 n).val - 2 ^ n := by
             rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
           rw [hsub] at h1; omega
       have hsum2 : (2 ^ n - (x.1 n).val) % 2 ^ n + (x.1 n).val = 2 ^ n := by
         by_contra hne
         by_cases hlt1 : (2 ^ n - (x.1 n).val) % 2 ^ n + (x.1 n).val < 2 ^ n
         · rw [Nat.mod_eq_of_lt hlt1] at h2; omega
         · have hsub : ((2 ^ n - (x.1 n).val) % 2 ^ n + (x.1 n).val) % 2 ^ n =
               (2 ^ n - (x.1 n).val) % 2 ^ n + (x.1 n).val - 2 ^ n := by
             rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
           rw [hsub] at h2; omega
       omega⟩

private instance : Zero Z2 := ⟨z2Zero⟩
private instance : Add Z2 := ⟨z2Add⟩
private instance : Neg Z2 := ⟨z2Neg⟩

private instance z2AddGroup : AddGroup Z2 where
  zero := z2Zero
  add := z2Add
  neg := z2Neg
  add_assoc x y z := by
    apply Subtype.ext; funext n; apply Fin.ext
    change (((x.1 n).val + (y.1 n).val) % 2 ^ n + (z.1 n).val) % 2 ^ n =
      ((x.1 n).val + ((y.1 n).val + (z.1 n).val) % 2 ^ n) % 2 ^ n
    rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
  zero_add x := by
    apply Subtype.ext; funext n; apply Fin.ext
    change (0 + (x.1 n).val) % 2 ^ n = (x.1 n).val
    rw [Nat.zero_add, Nat.mod_eq_of_lt (x.1 n).isLt]
  add_zero x := by
    apply Subtype.ext; funext n; apply Fin.ext
    change ((x.1 n).val + 0) % 2 ^ n = (x.1 n).val
    rw [Nat.add_zero, Nat.mod_eq_of_lt (x.1 n).isLt]
  neg_add_cancel x := by
    apply Subtype.ext; funext n; apply Fin.ext
    change ((2 ^ n - (x.1 n).val) % 2 ^ n + (x.1 n).val) % 2 ^ n = 0
    rw [Nat.mod_add_mod, Nat.sub_add_cancel (Nat.le_of_lt (x.1 n).isLt), Nat.mod_self]
  nsmul := nsmulRec
  zsmul := zsmulRec

-- ============================================================================
-- Section 2: Topology on `Z2` (subspace of `∀ n, Fin (2 ^ n)`)
-- ============================================================================

private lemma isClosed_isCompat : IsClosed { f : Ambient | IsCompat f } := by
  have heq : { f : Ambient | IsCompat f } =
      ⋂ n : ℕ, { f : Ambient | (f (n + 1)).val % 2 ^ n = (f n).val } := by
    ext f; simp [IsCompat]
  rw [heq]
  refine isClosed_iInter fun n => ?_
  exact isClosed_eq
    ((continuous_of_discreteTopology (f := fun a : Fin (2 ^ (n + 1)) => a.val % 2 ^ n)).comp (continuous_apply (n + 1)))
    ((continuous_of_discreteTopology (f := fun a : Fin (2 ^ n) => a.val)).comp (continuous_apply n))

private lemma z2_compact : CompactSpace Z2 :=
  isCompact_iff_compactSpace.mp isClosed_isCompat.isCompact

private lemma z2_t2 : T2Space Z2 := inferInstance

private lemma z2_totallyDisconnected : TotallyDisconnectedSpace Z2 := inferInstance

private instance z2_isTopologicalAddGroup : IsTopologicalAddGroup Z2 where
  continuous_add := by
    rw [continuous_induced_rng, continuous_pi_iff]
    intro n
    have h1 : Continuous (fun p : Z2 × Z2 => (p.1.1 n, p.2.1 n)) :=
      ((continuous_apply n).comp continuous_subtype_val |>.comp continuous_fst).prodMk
        ((continuous_apply n).comp continuous_subtype_val |>.comp continuous_snd)
    exact (continuous_of_discreteTopology (f := fun q : Fin (2 ^ n) × Fin (2 ^ n) =>
      (⟨(q.1.val + q.2.val) % 2 ^ n, Nat.mod_lt _ (two_pow_pos n)⟩ : Fin (2 ^ n)))).comp h1
  continuous_neg := by
    rw [continuous_induced_rng, continuous_pi_iff]
    intro n
    have h1 : Continuous (fun x : Z2 => x.1 n) :=
      (continuous_apply n).comp continuous_subtype_val
    exact (continuous_of_discreteTopology (f := fun q : Fin (2 ^ n) =>
      (⟨(2 ^ n - q.val) % 2 ^ n, Nat.mod_lt _ (two_pow_pos n)⟩ : Fin (2 ^ n)))).comp h1

private lemma z2_infinite : Infinite Z2 := by
  refine Infinite.of_injective (fun k : ℕ => (⟨fun n => ⟨k % 2 ^ n, Nat.mod_lt _ (two_pow_pos n)⟩,
    fun n => mod_two_pow_of_le (Nat.le_succ n)⟩ : Z2)) ?_
  intro k1 k2 heq
  let m := max k1 k2 + 1
  have hm1 : k1 < 2 ^ m := lt_of_le_of_lt (le_max_left k1 k2) (lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_of_lt (Nat.lt_two_pow_self)))
  have hm2 : k2 < 2 ^ m := lt_of_le_of_lt (le_max_right k1 k2) (lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_of_lt (Nat.lt_two_pow_self)))
  have hv := congrArg (fun x : Z2 => (x.1 m).val) heq
  dsimp only at hv
  rw [Nat.mod_eq_of_lt hm1, Nat.mod_eq_of_lt hm2] at hv
  exact hv

-- ============================================================================
-- Section 3: Closed subgroups of `Z2` are `⊥` or `U k = { x | x k = 0 }`
-- ============================================================================

section Z2Subgroups

private lemma z2_nsmul_val (x : Z2) (m n : ℕ) :
    ((m • x).1 n).val = (m * (x.1 n).val) % 2 ^ n := by
  induction m with
  | zero =>
    rw [zero_nsmul]
    change 0 = (0 * (x.1 n).val) % 2 ^ n
    simp
  | succ m ih =>
    rw [succ_nsmul]
    change (((m • x).1 n).val + (x.1 n).val) % 2 ^ n = ((m + 1) * (x.1 n).val) % 2 ^ n
    rw [ih, Nat.mod_add_mod, Nat.succ_mul]

private lemma addSubgroup_isClosed_of_isOpen {G : Type} [AddGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] (H : AddSubgroup G) (hopen : IsOpen (H : Set G)) :
    IsClosed (H : Set G) := by
  rw [← isOpen_compl_iff]
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  refine ⟨(fun y => x + y) '' (H : Set G), ?_, ?_, ⟨0, H.zero_mem, add_zero x⟩⟩
  · rintro _ ⟨h, hh, rfl⟩ hxH
    have : x ∈ H := by
      have h1 := H.sub_mem hxH hh
      simpa using h1
    exact hx this
  · simpa [Homeomorph.addLeft] using (Homeomorph.addLeft x).isOpenMap _ hopen

private def U (k : ℕ) : @AddSubgroup Z2 z2AddGroup :=
  letI : AddGroup Z2 := z2AddGroup
  { carrier := { x : Z2 | (x.1 k).val = 0 }
    zero_mem' := rfl
    add_mem' := fun {a b} ha hb => by
      change ((a.1 k).val + (b.1 k).val) % 2 ^ k = 0
      rw [ha, hb]; simp
    neg_mem' := fun {a} ha => by
      change (2 ^ k - (a.1 k).val) % 2 ^ k = 0
      rw [ha, Nat.sub_zero, Nat.mod_self] }

private lemma U_isOpen (k : ℕ) : IsOpen ((U k : @AddSubgroup Z2 z2AddGroup) : Set Z2) := by
  have hcont : Continuous (fun x : Z2 => (x.1 k).val) :=
    continuous_of_discreteTopology.comp ((continuous_apply k).comp continuous_subtype_val)
  exact isOpen_discrete ({0} : Set ℕ) |>.preimage hcont

private lemma U_ne_bot (k : ℕ) : U k ≠ (⊥ : @AddSubgroup Z2 z2AddGroup) := by
  let _ : AddGroup Z2 := z2AddGroup
  intro heq
  let x : Z2 := (2 ^ k) • z2One
  have hxU : x ∈ U k := by
    change (x.1 k).val = 0
    dsimp only [x]
    rw [z2_nsmul_val]
    exact Nat.mul_mod_right (2 ^ k) _
  have hx0 : x = 0 := by rw [heq] at hxU; exact hxU
  have hv := congrArg (fun y : Z2 => (y.1 (k + 1)).val) hx0
  dsimp only [x] at hv
  rw [z2_nsmul_val] at hv
  change (2 ^ k * (1 % 2 ^ (k + 1))) % 2 ^ (k + 1) = 0 at hv
  have h1lt : 1 < 2 ^ (k + 1) := by
    have : 2 ^ k ≥ 1 := two_pow_pos k
    rw [Nat.pow_succ]; omega
  rw [Nat.mod_eq_of_lt h1lt, Nat.mul_one, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self k))] at hv
  have := two_pow_pos k; omega

-- Key lemma: if x ∈ U k \ U (k + 1), then the topological closure of ⟨x⟩ is U k!
private lemma closure_singleton_eq_U (k : ℕ) (x : Z2)
    (hxk : (x.1 k).val = 0) (hxk1 : (x.1 (k + 1)).val ≠ 0) :
    letI : AddGroup Z2 := z2AddGroup
    (AddSubgroup.closure ({x} : Set Z2)).topologicalClosure = U k := by
  let _ : AddGroup Z2 := z2AddGroup
  let _ : IsTopologicalAddGroup Z2 := z2_isTopologicalAddGroup
  apply le_antisymm
  · have hcl : IsClosed ((U k : AddSubgroup Z2) : Set Z2) :=
      addSubgroup_isClosed_of_isOpen (U k) (U_isOpen k)
    exact AddSubgroup.topologicalClosure_minimal _ ((AddSubgroup.closure_le _).mpr (Set.singleton_subset_iff.mpr hxk)) hcl
  · intro y hy
    change y ∈ closure ((AddSubgroup.closure ({x} : Set Z2) : Set Z2))
    rw [mem_closure_iff]
    intro O hO hyO
    rw [isOpen_induced_iff] at hO
    rcases hO with ⟨V, hV, rfl⟩
    rw [isOpen_pi_iff] at hV
    rcases hV y.1 hyO with ⟨I, u, hu, hIu⟩
    let N := max (k + 1) (I.sup id)
    have hkN : k ≤ N := le_trans (Nat.le_succ k) (le_max_left (k + 1) (I.sup id))
    have hk1N : k + 1 ≤ N := le_max_left (k + 1) (I.sup id)
    have hxkN : 2 ^ k ∣ (x.1 N).val := by
      have h := z2_compat_le x hkN
      rw [hxk] at h
      exact Nat.dvd_of_mod_eq_zero h
    have hykN : 2 ^ k ∣ (y.1 N).val := by
      have h := z2_compat_le y hkN
      rw [hy] at h
      exact Nat.dvd_of_mod_eq_zero h
    rcases hxkN with ⟨ux, hux⟩
    rcases hykN with ⟨uy, huy⟩
    -- ux is odd!
    have hux_odd : ux % 2 = 1 := by
      have h1 := z2_compat_le x hk1N
      rw [hux] at h1
      have h2 : (2 ^ k * ux) % (2 ^ k * 2) = (x.1 (k + 1)).val := by
        rw [← Nat.pow_succ]; exact h1
      rw [Nat.mul_mod_mul_left] at h2
      by_contra hne
      have heven : ux % 2 = 0 := by omega
      rw [heven, Nat.mul_zero] at h2
      exact hxk1 h2.symm
    -- Since ux is odd, gcd(ux, 2^(N-k)) = 1, so ∃ m, (m * ux) % 2^(N-k) = uy % 2^(N-k)!
    have hcop : Nat.Coprime ux (2 ^ (N - k)) := by
      have h2 : Nat.Coprime ux 2 := by
        rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, hux_odd]; rfl
      exact h2.pow_right (N - k)
    -- By Chinese/Bezout or Nat.gcdA: ∃ inv : ℕ, (inv * ux) % 2^(N-k) = 1 % 2^(N-k)
    have hinv : ∃ inv : ℕ, (inv * ux) % 2 ^ (N - k) = 1 % 2 ^ (N - k) := by
      have hbez : ∃ s t : ℤ, (ux : ℤ) * s + (2 ^ (N - k) : ℤ) * t = 1 := by
        refine ⟨Nat.gcdA ux (2 ^ (N - k)), Nat.gcdB ux (2 ^ (N - k)), ?_⟩
        have h := Nat.gcd_eq_gcd_ab ux (2 ^ (N - k))
        rw [hcop.gcd_eq_one] at h
        simpa using h.symm
      rcases hbez with ⟨s, t, hst⟩
      let M := 2 ^ (N - k)
      have hM : 0 < M := two_pow_pos (N - k)
      let inv : ℕ := (s % (M : ℤ)).toNat
      have hinv_eq : (inv : ℤ) = s % (M : ℤ) := by
        have hnn : 0 ≤ s % (M : ℤ) := Int.emod_nonneg s (by omega)
        exact Int.toNat_of_nonneg hnn
      refine ⟨inv, ?_⟩
      have hmod : ((inv * ux : ℕ) : ℤ) % (M : ℤ) = (1 : ℤ) % (M : ℤ) := by
        push_cast
        rw [hinv_eq, Int.mul_emod, Int.emod_emod, ← Int.mul_emod, Int.mul_comm s (ux : ℤ)]
        have h1 : (ux : ℤ) * s = 1 + (M : ℤ) * (-t) := by
          dsimp only [M]; push_cast; linarith
        rw [h1, Int.add_mul_emod_self_left]
      exact Int.ofNat.inj (by simpa [M] using hmod)
    rcases hinv with ⟨inv, hinv⟩
    let m := inv * uy
    have hm_eq : ((m • x).1 N).val = (y.1 N).val := by
      rw [z2_nsmul_val, hux, huy]
      have hpow : 2 ^ N = 2 ^ k * 2 ^ (N - k) := by
        rw [← Nat.pow_add, Nat.add_sub_of_le hkN]
      rw [hpow, show m * (2 ^ k * ux) = 2 ^ k * (m * ux) by ring, Nat.mul_mod_mul_left]
      have h1 : (m * ux) % 2 ^ (N - k) = uy % 2 ^ (N - k) := by
        dsimp only [m]
        rw [show inv * uy * ux = uy * (inv * ux) by ring, Nat.mul_mod, hinv,
            ← Nat.mul_mod, Nat.mul_one]
      rw [h1]
      have huy_lt : uy < 2 ^ (N - k) := by
        have hlt := (y.1 N).isLt
        rw [huy, hpow] at hlt
        exact Nat.lt_of_mul_lt_mul_left hlt
      rw [Nat.mod_eq_of_lt huy_lt]
    -- Therefore m • x ∈ Subtype.val ⁻¹' V and m • x ∈ AddSubgroup.closure {x}!
    refine ⟨m • x, ?_, (AddSubgroup.closure ({x} : Set Z2)).nsmul_mem (AddSubgroup.subset_closure rfl) m⟩
    apply hIu
    intro i hi
    have hiN : i ≤ N := le_trans (Finset.le_sup (f := id) hi) (le_max_right (k + 1) (I.sup id))
    have hcoord : ((m • x).1 i) = y.1 i := by
      apply Fin.ext
      rw [← z2_compat_le (m • x) hiN, ← z2_compat_le y hiN, hm_eq]
    rw [hcoord]
    exact (hu i hi).2

-- Every nonzero closed subgroup of Z2 is U k for some k : ℕ
private lemma closed_subgroup_eq_U (H : @AddSubgroup Z2 z2AddGroup)
    (hclosed : IsClosed (H : Set Z2)) (hne : H ≠ (⊥ : @AddSubgroup Z2 z2AddGroup)) :
    ∃ k : ℕ, H = U k := by
  classical
  let _ : AddGroup Z2 := z2AddGroup
  let _ : IsTopologicalAddGroup Z2 := z2_isTopologicalAddGroup
  have hex : ∃ n : ℕ, ∃ x ∈ H, (x.1 n).val ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hne
    ext x
    simp only [AddSubgroup.mem_bot]
    constructor
    · intro hx
      apply Subtype.ext; funext n; apply Fin.ext
      exact hall n x hx
    · rintro rfl; exact H.zero_mem
  have hn0 : ∃ x ∈ H, (x.1 (Nat.find hex)).val ≠ 0 := Nat.find_spec hex
  have hn0_pos : 0 < Nat.find hex := by
    by_contra h0
    have heq : Nat.find hex = 0 := by omega
    rcases hn0 with ⟨x, _, hne0⟩
    rw [heq] at hne0
    have := (x.1 0).isLt
    omega
  let k := Nat.find hex - 1
  have hk_succ : k + 1 = Nat.find hex := by omega
  rcases hn0 with ⟨x, hxH, hxk1⟩
  have hxk : (x.1 k).val = 0 := by
    by_contra hne0
    exact Nat.find_min hex (by omega : k < Nat.find hex) ⟨x, hxH, hne0⟩
  rw [← hk_succ] at hxk1
  refine ⟨k, ?_⟩
  apply le_antisymm
  · intro y hyH
    change (y.1 k).val = 0
    by_contra hne0
    exact Nat.find_min hex (by omega : k < Nat.find hex) ⟨y, hyH, hne0⟩
  · rw [← closure_singleton_eq_U k x hxk hxk1]
    exact AddSubgroup.topologicalClosure_minimal _ ((AddSubgroup.closure_le _).mpr (Set.singleton_subset_iff.mpr hxH)) hclosed

private lemma U_anti {j k : ℕ} (h : U j ≤ U k) : k ≤ j := by
  let _ : AddGroup Z2 := z2AddGroup
  by_contra hlt
  have hjk : j + 1 ≤ k := by omega
  let x : Z2 := (2 ^ j) • z2One
  have hxUj : x ∈ U j := by
    change (x.1 j).val = 0
    dsimp only [x]
    rw [z2_nsmul_val]
    exact Nat.mul_mod_right (2 ^ j) _
  have hxUk : x ∈ U k := h hxUj
  have hx0 : (x.1 (j + 1)).val = 0 := by
    rw [← z2_compat_le x hjk, hxUk]; simp
  dsimp only [x] at hx0
  rw [z2_nsmul_val] at hx0
  change (2 ^ j * (1 % 2 ^ (j + 1))) % 2 ^ (j + 1) = 0 at hx0
  have h1lt : 1 < 2 ^ (j + 1) := by have := two_pow_pos j; rw [Nat.pow_succ]; omega
  rw [Nat.mod_eq_of_lt h1lt, Nat.mul_one, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self j))] at hx0
  have := two_pow_pos j; omega

private lemma hasRank_U (k : ℕ) :
    letI : AddGroup Z2 := z2AddGroup
    letI : IsTopologicalAddGroup Z2 := z2_isTopologicalAddGroup
    HasRank (U k) 1 := by
  let _ : AddGroup Z2 := z2AddGroup
  let _ : IsTopologicalAddGroup Z2 := z2_isTopologicalAddGroup
  constructor
  · let x : Z2 := (2 ^ k) • z2One
    have hxk : (x.1 k).val = 0 := by
      dsimp only [x]
      rw [z2_nsmul_val]; exact Nat.mul_mod_right (2 ^ k) _
    have hxk1 : (x.1 (k + 1)).val ≠ 0 := by
      dsimp only [x]
      rw [z2_nsmul_val]
      change (2 ^ k * (1 % 2 ^ (k + 1))) % 2 ^ (k + 1) ≠ 0
      have h1lt : 1 < 2 ^ (k + 1) := by have := two_pow_pos k; rw [Nat.pow_succ]; omega
      rw [Nat.mod_eq_of_lt h1lt, Nat.mul_one, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self k))]
      have := two_pow_pos k; omega
    refine ⟨{x}, Finset.card_singleton x, ?_⟩
    rw [Finset.coe_singleton]
    exact closure_singleton_eq_U k x hxk hxk1
  · intro S hS
    by_contra hlt
    have h0 : S.card = 0 := by omega
    rw [Finset.card_eq_zero] at h0
    subst h0
    simp only [Finset.coe_empty, AddSubgroup.closure_empty] at hS
    have hbot_cl : (⊥ : AddSubgroup Z2).topologicalClosure = ⊥ := by
      apply le_antisymm
      · exact AddSubgroup.topologicalClosure_minimal _ le_rfl (isClosed_singleton (x := (0 : Z2)))
      · exact AddSubgroup.le_topologicalClosure _
    rw [hbot_cl] at hS
    exact U_ne_bot k hS.symm

end Z2Subgroups

end OMA.S_mo_167918

theorem OMA.solution : type_of% @OMA.S_mo_167918.main := by
  classical
  refine ⟨OMA.S_mo_167918.Z2, OMA.S_mo_167918.z2AddGroup, inferInstance,
          OMA.S_mo_167918.z2_isTopologicalAddGroup,
          OMA.S_mo_167918.z2_compact, OMA.S_mo_167918.z2_t2,
          OMA.S_mo_167918.z2_totallyDisconnected, OMA.S_mo_167918.z2_infinite, ?_, ?_, ?_⟩
  · -- Noetherian on closed subgroups
    let _ : AddGroup OMA.S_mo_167918.Z2 := OMA.S_mo_167918.z2AddGroup
    let _ : IsTopologicalAddGroup OMA.S_mo_167918.Z2 := OMA.S_mo_167918.z2_isTopologicalAddGroup
    intro H hmono hclosed
    by_cases hall : ∀ i, H i = ⊥
    · exact ⟨0, fun j _ => by rw [hall 0, hall j]⟩
    · push Not at hall
      rcases hall with ⟨i0, hi0⟩
      have hne_ge : ∀ j, i0 ≤ j → H j ≠ ⊥ := fun j hij hbot =>
        hi0 (le_antisymm (hbot ▸ hmono hij) bot_le)
      have hex_k : ∀ j, i0 ≤ j → ∃ k, H j = OMA.S_mo_167918.U k :=
        fun j hij => OMA.S_mo_167918.closed_subgroup_eq_U (H j) (hclosed j) (hne_ge j hij)
      have hex_min : ∃ k : ℕ, ∃ j, i0 ≤ j ∧ H j = OMA.S_mo_167918.U k := by
        obtain ⟨k, hk⟩ := hex_k i0 le_rfl
        exact ⟨k, i0, le_rfl, hk⟩
      obtain ⟨i, hi_ge, hi_eq⟩ := Nat.find_spec hex_min
      refine ⟨i, fun j hij => ?_⟩
      obtain ⟨kj, hkj⟩ := hex_k j (le_trans hi_ge hij)
      have hle : OMA.S_mo_167918.U (Nat.find hex_min) ≤ OMA.S_mo_167918.U kj := by
        rw [← hi_eq, ← hkj]; exact hmono hij
      have hkj_le : kj ≤ Nat.find hex_min := OMA.S_mo_167918.U_anti hle
      have hkmin_le : Nat.find hex_min ≤ kj := Nat.find_min' hex_min ⟨j, le_trans hi_ge hij, hkj⟩
      have heq : Nat.find hex_min = kj := le_antisymm hkmin_le hkj_le
      rw [hi_eq, hkj, heq]
  · -- Just-infinite: every nonzero closed normal subgroup is open
    let _ : AddGroup OMA.S_mo_167918.Z2 := OMA.S_mo_167918.z2AddGroup
    intro N _ hclosed hne
    obtain ⟨k, rfl⟩ := OMA.S_mo_167918.closed_subgroup_eq_U N hclosed hne
    exact OMA.S_mo_167918.U_isOpen k
  · -- Rank d = 1 and Schreier's formula (1 - 1 = (1 - 1) * H.index)
    let _ : AddGroup OMA.S_mo_167918.Z2 := OMA.S_mo_167918.z2AddGroup
    let _ : IsTopologicalAddGroup OMA.S_mo_167918.Z2 := OMA.S_mo_167918.z2_isTopologicalAddGroup
    have htop : (⊤ : AddSubgroup OMA.S_mo_167918.Z2) = OMA.S_mo_167918.U 0 := by
      ext x
      simp only [AddSubgroup.mem_top, true_iff]
      change (x.1 0).val = 0
      have := (x.1 0).isLt; omega
    refine ⟨1, htop ▸ OMA.S_mo_167918.hasRank_U 0, fun H hopen => ?_⟩
    have hclosed : IsClosed (H : Set OMA.S_mo_167918.Z2) := OMA.S_mo_167918.addSubgroup_isClosed_of_isOpen H hopen
    have hne : H ≠ ⊥ := by
      intro hbot
      rw [hbot] at hopen
      rw [isOpen_induced_iff] at hopen
      rcases hopen with ⟨V, hV, hVeq⟩
      have h0V : (0 : OMA.S_mo_167918.Z2).1 ∈ V := by
        have : (0 : OMA.S_mo_167918.Z2) ∈ ((⊥ : AddSubgroup OMA.S_mo_167918.Z2) : Set OMA.S_mo_167918.Z2) := rfl
        rw [← hVeq] at this; exact this
      rw [isOpen_pi_iff] at hV
      rcases hV _ h0V with ⟨I, u, hu, hIu⟩
      let k := I.sup id + 1
      let x : OMA.S_mo_167918.Z2 := (2 ^ k) • OMA.S_mo_167918.z2One
      have hxV : x.1 ∈ V := by
        apply hIu
        intro i hi
        have hik : i ≤ k := le_trans (Finset.le_sup (f := id) hi) (Nat.le_succ _)
        have hxi : x.1 i = (0 : OMA.S_mo_167918.Z2).1 i := by
          apply Fin.ext
          dsimp only [x]
          rw [OMA.S_mo_167918.z2_nsmul_val]
          change (2 ^ k * (1 % 2 ^ i)) % 2 ^ i = 0
          exact Nat.dvd_iff_mod_eq_zero.mp (dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 hik) _)
        rw [hxi]; exact (hu i hi).2
      have hx0 : x = 0 := by
        have : x ∈ ((⊥ : AddSubgroup OMA.S_mo_167918.Z2) : Set OMA.S_mo_167918.Z2) := by
          rw [← hVeq]; exact hxV
        exact this
      have hv := congrArg (fun y : OMA.S_mo_167918.Z2 => (y.1 (k + 1)).val) hx0
      dsimp only [x] at hv
      rw [OMA.S_mo_167918.z2_nsmul_val] at hv
      change (2 ^ k * (1 % 2 ^ (k + 1))) % 2 ^ (k + 1) = 0 at hv
      have h1lt : 1 < 2 ^ (k + 1) := by have := OMA.S_mo_167918.two_pow_pos k; rw [Nat.pow_succ]; omega
      rw [Nat.mod_eq_of_lt h1lt, Nat.mul_one,
          Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self k))] at hv
      have := OMA.S_mo_167918.two_pow_pos k; omega
    obtain ⟨k, rfl⟩ := OMA.S_mo_167918.closed_subgroup_eq_U H hclosed hne
    exact ⟨1, OMA.S_mo_167918.hasRank_U k, by simp⟩

