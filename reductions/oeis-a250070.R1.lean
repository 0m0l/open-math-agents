import OMAStatements.S_oeis_a250070

/-!
A complete unimodality criterion and the maximum width in that case, followed by a reduction
of Hoft’s least-index conjecture. The three exceptional first indices are certified in Lean.
Source: https://oeis.org/A250070
Credit: @Deldor14
-/

open OMA.S_oeis_a250070
namespace WidthUnimodal

theorem row_iff (k j : ℕ) : j ≤ rowLen k ↔ j*(j+1) ≤ 2*k := by
  have hpos : 1 ≤ (8*k+1).sqrt := Nat.le_sqrt.mpr (by omega)
  unfold rowLen
  have h1 : j ≤ ((8*k+1).sqrt-1)/2 ↔ 2*j+1 ≤ (8*k+1).sqrt := by omega
  rw [h1,Nat.le_sqrt]
  constructor <;> intro h <;> nlinarith

theorem half_shape {k : ℕ} (hk : 1 ≤ rowLen k) :
    Unimodal k ↔ ∀ i j : ℕ, 1 ≤ i → i ≤ j → j ≤ rowLen k → width k i ≤ width k j := by
  let r := rowLen k
  change 1 ≤ r at hk
  constructor
  · rintro ⟨m,hm,up,down⟩ i j hi hij hj
    change j ≤ r at hj
    by_cases h : j ≤ m
    · have h' := up i j hi hij h
      simpa only [fullWidth, min_eq_left (show i ≤ 2*rowLen k-i by change i ≤ 2*r-i; omega),
        min_eq_left (show j ≤ 2*rowLen k-j by change j ≤ 2*r-j; omega)] using h'
    · have h' := down (2*r-j) (2*r-i) (by omega) (by omega) (by omega)
      change width k (min (2*r-i) (2*r-(2*r-i))) ≤ width k (min (2*r-j) (2*r-(2*r-j))) at h'
      simpa only [show 2*r-(2*r-i)=i by omega, show 2*r-(2*r-j)=j by omega,
        min_eq_right (show i ≤ 2*r-i by omega), min_eq_right (show j ≤ 2*r-j by omega)] using h'
  · intro hup
    refine ⟨r, Finset.mem_Icc.mpr ⟨hk,by change r ≤ 2*r-1; omega⟩,?_,?_⟩
    · intro i j h1 hij hj
      change width k (min i (2*r-i)) ≤ width k (min j (2*r-j))
      rw [min_eq_left (by omega : i ≤ 2*r-i),min_eq_left (by omega : j ≤ 2*r-j)]
      exact hup i j h1 hij hj
    · intro i j hi hij hj
      change j ≤ 2*r-1 at hj
      change width k (min j (2*r-j)) ≤ width k (min i (2*r-i))
      rw [min_eq_right (by omega : 2*r-j ≤ j),min_eq_right (by omega : 2*r-i ≤ i)]
      exact hup _ _ (by omega) (by omega) (by change 2*r-i ≤ r; omega)

private theorem next_width (k i : ℕ) : width k (i+1) = width k i + (-1)^(i+2)*t k (i+1) := by
  unfold width
  have hins : insert (i+1) (Finset.Icc 1 i) = Finset.Icc 1 (i+1) :=
    Finset.insert_Icc_right_eq_Icc_succ (a:=1) (b:=i) (by change 1 ≤ i+1; omega)
  rw [← hins, Finset.sum_insert (by simp)]
  abel

private theorem even_test {k l : ℕ} (hl : 0 < l) (hk : 0 < k) :
    (2*(l:ℤ) ∣ (k:ℤ)-l) ↔ ∃ w : ℕ, Odd w ∧ k=l*w := by
  constructor
  · rintro ⟨z,hz⟩
    have he : (k:ℤ)=l*(2*z+1) := by linarith only [hz,show (2*(l:ℤ))*z = l*(2*z+1)-l by ring]
    have hpos : 0 < (l:ℤ)*(2*z+1) := he ▸ (by exact_mod_cast hk)
    have hz0 : 0 ≤ z := by have := pos_of_mul_pos_right hpos (by positivity : 0 ≤ (l:ℤ)); omega
    lift z to ℕ using hz0
    exact ⟨2*z+1,⟨z,rfl⟩,by exact_mod_cast he⟩
  · rintro ⟨_,⟨q,rfl⟩,rfl⟩
    refine ⟨q,?_⟩
    push_cast
    ring

private theorem even_increment (k l : ℕ) :
    (-1:ℤ)^(2*l+1)*t k (2*l) = -(if (2*(l:ℤ) ∣ (k:ℤ)-l) then 1 else 0) := by
  have hsgn : (-1:ℤ)^(2*l+1) = -1 := by rw [pow_succ,pow_mul]; norm_num
  have hdiv : 2*l/2 = l := by omega
  by_cases hd : (2*(l:ℤ) ∣ (k:ℤ)-l) <;> simp [t,hsgn,hdiv,hd]

private theorem no_drop {a u i : ℕ} (hu : Odd u) (hi : 0 < i) (hsmall : i < 2*(2^a)) :
    0 ≤ (-1:ℤ)^(i+1) * t (2^a*u) i := by
  have hu0 : 0 < u := by obtain ⟨z,hz⟩ := hu; omega
  have hk : 0 < 2^a*u := by positivity
  rcases Nat.even_or_odd i with ⟨l,hl⟩ | ⟨l,hl⟩
  · have eq : i=2*l := by omega
    rw [eq,even_increment]
    have hfalse : ¬(2*(l:ℤ) ∣ ((2^a*u:ℕ):ℤ)-l) := by
      rintro hd
      obtain ⟨w,hw,he⟩ := (even_test (by omega) hk).mp hd
      have cp : (2^a).Coprime w := (Nat.coprime_two_left.mpr hw).pow_left a
      have hdiv : 2^a ∣ l*w := ⟨u,he.symm⟩
      have hl' : 2^a ∣ l := cp.dvd_of_dvd_mul_right hdiv
      have := Nat.le_of_dvd (by omega : 0<l) hl'
      omega
    rw [if_neg hfalse]; omega
  · have hsgn : (-1:ℤ)^(i+1) = 1 := by rw [show i+1=2*(l+1) by omega,pow_mul]; norm_num
    rw [hsgn,one_mul]
    unfold t
    split <;> split <;> omega

theorem unimodal_iff {a u : ℕ} (hu : Odd u) : Unimodal (2^a*u) ↔ u ≤ 2^(a+1) := by
  let v : ℕ := 2^a
  let k := v*u
  have hv : 0 < v := by dsimp [v]; positivity
  have hu0 : 0 < u := by obtain ⟨z,hz⟩ := hu; omega
  have hk : 0 < k := Nat.mul_pos hv hu0
  have hr : 1 ≤ rowLen k := (row_iff k 1).mpr (by omega)
  change Unimodal k ↔ u ≤ 2^(a+1)
  have he : 2^(a+1) = 2*v := by dsimp [v]; ring
  rw [he,half_shape hr]
  have cutoff : 2*v ≤ rowLen k ↔ 2*v+1 ≤ u := by
    rw [row_iff]
    change 2*v*(2*v+1) ≤ 2*(v*u) ↔ _
    rw [← Nat.mul_assoc,Nat.mul_le_mul_left_iff (by omega : 0 < 2*v)]
  constructor
  · intro hup
    by_contra! hbig
    have ht := hup (2*v-1) (2*v) (by omega) (by omega) (cutoff.mpr hbig)
    have hnext := next_width k (2*v-1)
    rw [show 2*v-1+1=2*v by omega,show 2*v-1+2=2*v+1 by omega,even_increment] at hnext
    have hd := (even_test (l:=v) hv hk).mpr ⟨u,hu,rfl⟩
    rw [if_pos hd] at hnext
    omega
  · intro hsmall i j _ hij
    induction j,hij using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ j hij ih =>
      intro hj
      have hcut : rowLen k < 2*v := by by_contra! hh; have := cutoff.mp hh; omega
      have hstep := no_drop (i:=j+1) hu (by omega) (show j+1 < 2*v by omega)
      have hh := next_width k j
      change 0 ≤ (-1:ℤ)^(j+2)*t k (j+1) at hstep
      exact (ih (by omega)).trans (by omega)

theorem unimodal_single {k : ℕ} (hk : 0 < k) (hu : Unimodal k) : SinglePart k := by
  have hr : 1 ≤ rowLen k := (row_iff k 1).mpr (by omega)
  have first : width k 1 = 1 := by simp [width,t]
  intro i hi
  obtain ⟨hl,hh⟩ := Finset.mem_Icc.mp hi
  have hmid : min i (2*rowLen k-i) ≤ rowLen k := by omega
  have h := (half_shape hr).mp hu 1 _ le_rfl (by omega) hmid
  change width k (min i (2*rowLen k-i)) ≠ 0
  omega

private theorem initial_increment {a u i : ℕ} (hu : Odd u) (hi : 0 < i)
    (hlt : i < 2*2^a) : (-1:ℤ)^(i+1)*t (2^a*u) i = if i ∣ u then 1 else 0 := by
  rcases Nat.even_or_odd i with he|ho
  · obtain ⟨l,hl⟩ := he
    have hx : i=2*l := by omega
    have hn : ¬ i ∣ u := by
      rintro ⟨w,hw⟩
      have hh : Even u := ⟨l*w,by rw [hw,hx];ring⟩
      exact (Nat.not_even_iff_odd.mpr hu) hh
    have hpos := no_drop hu hi hlt
    rw [hx,even_increment] at hpos
    rw [if_neg hn,hx,even_increment]
    split <;> omega
  · have hm : i%2=1 := Nat.odd_iff.mp ho
    have hs : (-1:ℤ)^(i+1)=1 := by
      obtain ⟨l,hl⟩ := ho
      rw [show i+1=2*(l+1) by omega,pow_mul]; norm_num
    have hh : ((i:ℤ) ∣ ((2^a*u:ℕ):ℤ)) ↔ i ∣ u := by
      rw [Int.natCast_dvd_natCast]
      exact (ho.coprime_two_right.pow_right a).dvd_mul_left
    rw [hs,one_mul,t,if_pos hm,if_congr hh rfl rfl]

/-- At a unimodal index the largest width is precisely the number of divisors of its odd part. -/
theorem unimodal_max {a u : ℕ} (hu : Odd u) (hupp : u ≤ 2^(a+1)) :
    HasMaxWidth (2^a*u) u.divisors.card := by
  let k := 2^a*u
  have hv : 0 < (2:ℕ)^a := by positivity
  have hu0 : 0 < u := by obtain ⟨w,hw⟩ := hu; omega
  have h2 : u+1 ≤ 2*2^a := by
    rw [pow_succ'] at hupp
    obtain ⟨w,hw⟩ := hu
    omega
  have hr : u ≤ rowLen k := by
    apply (row_iff _ _).mpr
    change u*(u+1) ≤ 2*(2^a*u)
    calc u*(u+1) ≤ u*(2*2^a) := Nat.mul_le_mul_left u h2
         _ = _ := by ring
  have hcut : rowLen k < 2*2^a := by
    by_contra! hle
    have hh := (row_iff k _).mp hle
    change 2*2^a*(2*2^a+1) ≤ 2*(2^a*u) at hh
    rw [← Nat.mul_assoc,Nat.mul_le_mul_left_iff (by omega : 0<2*2^a)] at hh
    omega
  have hset : ((Finset.Icc 1 (rowLen k)).filter (· ∣ u)) = u.divisors := by
    ext d
    simp only [Finset.mem_filter,Finset.mem_Icc,Nat.mem_divisors]
    constructor
    · exact fun h => ⟨h.2,hu0.ne'⟩
    · intro ⟨hd,_⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hd hu0,(Nat.le_of_dvd hu0 hd).trans hr⟩,hd⟩
  have hend : width k (rowLen k) = (u.divisors.card : ℤ) := by
    unfold width
    calc _ = ∑ i ∈ Finset.Icc 1 (rowLen k), (if i ∣ u then (1:ℤ) else 0) := by
           apply Finset.sum_congr rfl
           intro i hi
           obtain ⟨h1,h2⟩ := Finset.mem_Icc.mp hi
           exact initial_increment hu h1 (lt_of_le_of_lt h2 hcut)
         _ = _ := by rw [← Finset.sum_filter]; simp [hset]
  have huShape := (unimodal_iff hu).mpr hupp
  change HasMaxWidth k _
  refine ⟨⟨rowLen k,Finset.mem_Icc.mpr ⟨by omega,le_rfl⟩,hend⟩,?_⟩
  intro i hi
  obtain ⟨h1,h2⟩ := Finset.mem_Icc.mp hi
  rw [←hend]
  exact (half_shape (k:=k) (by omega)).mp huShape i _ h1 h2 le_rfl

end WidthUnimodal
namespace OMA.R_oeis_a250070_R1

open OMA.S_oeis_a250070 WidthUnimodal

private instance (k : ℕ) (n : ℤ) : Decidable (HasMaxWidth k n) := by
  unfold HasMaxWidth
  infer_instance

private theorem first_term (n k : ℕ) (hk : 0 < k) (hm : HasMaxWidth k n)
    (ht : ∀ j : Fin k, 0 < j.val → ¬HasMaxWidth j.val n) : IsTerm n k := by
  refine ⟨⟨hk,hm⟩,?_⟩
  rintro j ⟨hj,hwidth⟩
  by_contra! hlt
  exact ht ⟨j,hlt⟩ hj hwidth

private theorem initial_records : IsTerm 1 1 ∧ IsTerm 2 6 ∧ IsTerm 4 120 := by
  set_option maxRecDepth 20000 in
  exact ⟨first_term 1 1 (by decide) (by decide +kernel) (by decide +kernel),
    first_term 2 6 (by decide) (by decide +kernel) (by decide +kernel),
    first_term 4 120 (by decide) (by decide +kernel) (by decide +kernel)⟩

theorem small_shape {n k : ℕ} (ht : IsTerm n k) (h : n=1 ∨ n=2 ∨ n=4) : Unimodal k := by
  rcases h with rfl|rfl|rfl
  · have eq := IsLeast.unique ht initial_records.1
    rw [eq]
    exact (unimodal_iff (a:=0) (u:=1) (by decide)).mpr (by decide)
  · have eq := IsLeast.unique ht initial_records.2.1
    rw [eq]
    exact (unimodal_iff (a:=1) (u:=3) (by decide)).mpr (by decide)
  · have eq := IsLeast.unique ht initial_records.2.2
    rw [eq]
    exact (unimodal_iff (a:=3) (u:=15) (by decide)).mpr (by decide)

/-- For a non-unimodal first occurrence of a width, each leg has nonzero width. -/
def H1 : Prop := ∀ n a u : ℕ, 1 ≤ n → Odd u → 2^(a+1) < u →
  IsTerm n (2^a*u) → SinglePart (2^a*u)

/-- A unimodal candidate with nonexceptional divisor count can be beaten at the same width. -/
def H2 : Prop := ∀ a u : ℕ, Odd u → u ≤ 2^(a+1) →
  u.divisors.card ≠ 1 → u.divisors.card ≠ 2 → u.divisors.card ≠ 4 →
  ∃ j : ℕ, 0 < j ∧ j < 2^a*u ∧ HasMaxWidth j u.divisors.card

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a250070.main := by
  intro single earlier n k hn ht
  have hk : 0 < k := ht.1.1
  obtain ⟨a,u,hu,rfl⟩ := Nat.exists_eq_two_pow_mul_odd hk.ne'
  by_cases h : u ≤ 2^(a+1)
  · have shape := (unimodal_iff hu).mpr h
    refine ⟨unimodal_single hk shape,⟨fun _ => ?_,fun _ => shape⟩⟩
    have hm := unimodal_max hu h
    have htmax := ht.1.2
    obtain ⟨⟨i,hi,he⟩,hupp⟩ := htmax
    obtain ⟨⟨j,hj,hf⟩,hv⟩ := hm
    have h₁ := hupp j hj
    have h₂ := hv i hi
    have hcard : u.divisors.card=n := by omega
    by_contra! no
    obtain ⟨j,hp,hj,hw⟩ := earlier a u hu h (by omega) (by omega) (by omega)
    rw [hcard] at hw
    have := ht.2 (show j ∈ {j : ℕ | 1 ≤ j ∧ HasMaxWidth j n} from ⟨hp,hw⟩)
    omega
  · have no : ¬Unimodal (2^a*u) := fun hs => h ((unimodal_iff hu).mp hs)
    exact ⟨single n a u hn hu (by omega) ht,⟨fun hs => (no hs).elim,small_shape ht⟩⟩

end OMA.R_oeis_a250070_R1
