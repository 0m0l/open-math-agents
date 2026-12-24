import OMAStatements.S_mo_469580
import Mathlib
-- Credit: @pankajarm

namespace X150W2b
open OMA.S_mo_469580

abbrev V := Word3 →₀ ℚ

noncomputable def cons (a : Fin 3) : V →ₗ[ℚ] V :=
  Finsupp.lmapDomain ℚ ℚ (List.cons a)

noncomputable def f0 : Word3 → V
  | 1 :: u => -(cons 1 (f0 u)) - Finsupp.single (2 :: 2 :: u) 2
  | u => Finsupp.single (0 :: u) 1

noncomputable def L0 : V →ₗ[ℚ] V := Finsupp.lsum ℚ (fun u => LinearMap.toSpanSingleton ℚ V (f0 u))

noncomputable def Lt : Fin 3 → V →ₗ[ℚ] V
  | 0 => L0
  | 1 => cons 1
  | 2 => cons 2

theorem cons_single (a : Fin 3) (u : Word3) (c : ℚ) :
    cons a (Finsupp.single u c) = Finsupp.single (a :: u) c := by
  simp [cons, Finsupp.mapDomain_single]

theorem L0_single (u : Word3) : L0 (Finsupp.single u 1) = f0 u := by
  simp [L0]

noncomputable def nfv : Word3 → V
  | [] => Finsupp.single [] 1
  | a :: w => Lt a (nfv w)

theorem nfv_append (p s : Word3) : nfv (p ++ s) = p.foldr (fun a x => Lt a x) (nfv s) := by
  induction p with
  | nil => rfl
  | cons a p ih => simp [nfv, ih]

theorem rel_op (x : V) : L0 (cons 1 x) + cons 1 (L0 x) + (2:ℚ) • cons 2 (cons 2 x) = 0 := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    calc _ = (L0 (cons 1 x) + cons 1 (L0 x) + (2:ℚ) • cons 2 (cons 2 x)) +
        (L0 (cons 1 y) + cons 1 (L0 y) + (2:ℚ) • cons 2 (cons 2 y)) := by
          simp only [map_add, smul_add]; abel
      _ = 0 := by rw [hx, hy, add_zero]
  | single u c =>
    have h : Finsupp.single u c = c • Finsupp.single u (1 : ℚ) := by simp
    rw [h]
    simp only [map_smul, cons_single, L0_single]
    rw [f0]
    ext w
    simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.sub_apply, Finsupp.neg_apply,
      Finsupp.single_apply, Finsupp.coe_zero, Pi.zero_apply, smul_eq_mul]
    split_ifs <;> ring

theorem foldr_zero (p : Word3) : p.foldr (fun a x => Lt a x) (0 : V) = 0 := by
  induction p with
  | nil => rfl
  | cons a p ih => simp [ih]

theorem foldr_add (p : Word3) (x y : V) :
    p.foldr (fun a x => Lt a x) (x + y) =
      p.foldr (fun a x => Lt a x) x + p.foldr (fun a x => Lt a x) y := by
  induction p with
  | nil => rfl
  | cons a p ih => simp [ih]

theorem foldr_smul (p : Word3) (c : ℚ) (x : V) :
    p.foldr (fun a x => Lt a x) (c • x) = c • p.foldr (fun a x => Lt a x) x := by
  induction p with
  | nil => rfl
  | cons a p ih => simp [ih]

def S (n : ℕ) : Submodule ℚ V := Finsupp.supported ℚ ℚ {u : Word3 | IsUVFree u ∧ u.length = n}

theorem uv_cons_ne1 (a : Fin 3) (u : Word3) (ha : a ≠ 0) (hu : IsUVFree u) : IsUVFree (a :: u) := by
  cases u with
  | nil => trivial
  | cons b r => exact ⟨fun h => ha h.1, hu⟩

theorem uv_tail (a : Fin 3) (u : Word3) (hu : IsUVFree (a :: u)) : IsUVFree u := by
  cases u with
  | nil => trivial
  | cons b r => exact hu.2

theorem single_S (u : Word3) (c : ℚ) (hu : IsUVFree u) :
    Finsupp.single u c ∈ S u.length :=
  Finsupp.single_mem_supported ℚ c ⟨hu, rfl⟩

theorem S_le_comap (n : ℕ) (g : V →ₗ[ℚ] V)
    (hg : ∀ u : Word3, IsUVFree u → u.length = n → g (Finsupp.single u 1) ∈ S (n + 1)) :
    S n ≤ (S (n + 1)).comap g := by
  unfold S
  rw [Finsupp.supported_eq_span_single, Submodule.span_le]
  rintro _ ⟨u, ⟨hu, hl⟩, rfl⟩
  exact hg u hu hl

theorem f0_S : ∀ u : Word3, IsUVFree u → f0 u ∈ S (u.length + 1)
  | [], _ => by
    have : f0 [] = Finsupp.single [0] 1 := by simp [f0]
    rw [this]; exact single_S [0] 1 trivial
  | a :: r, hu => by
    fin_cases a
    · have : f0 (0 :: r) = Finsupp.single (0 :: 0 :: r) 1 := by simp [f0]
      show f0 (0 :: r) ∈ S ((0 :: r).length + 1)
      rw [this]
      exact single_S _ 1 ⟨by decide, hu⟩
    · have hr := uv_tail _ _ hu
      have ih := f0_S r hr
      have : f0 (1 :: r) = -(cons 1 (f0 r)) - Finsupp.single (2 :: 2 :: r) 2 := by simp [f0]
      show f0 (1 :: r) ∈ S ((1 :: r).length + 1)
      rw [this]
      refine Submodule.sub_mem _ (Submodule.neg_mem _ ?_) ?_
      · exact S_le_comap _ (cons 1) (fun v hv hl => by
          rw [cons_single]; have := single_S (1 :: v) 1 (uv_cons_ne1 1 v (by decide) hv)
          simpa [hl] using this) ih
      · have := single_S (2 :: 2 :: r) 2
          (uv_cons_ne1 2 _ (by decide) (uv_cons_ne1 2 _ (by decide) hr))
        simpa using this
    · have : f0 (2 :: r) = Finsupp.single (0 :: 2 :: r) 1 := by simp [f0]
      show f0 (2 :: r) ∈ S ((2 :: r).length + 1)
      rw [this]
      exact single_S _ 1 ⟨by decide, hu⟩

theorem Lt_S (a : Fin 3) (n : ℕ) : S n ≤ (S (n + 1)).comap (Lt a) := by
  apply S_le_comap
  intro u hu hl
  fin_cases a
  · simp only [Lt, L0_single]
    have := f0_S u hu; rwa [hl] at this
  · simp only [Lt, cons_single]
    have := single_S (1 :: u) 1 (uv_cons_ne1 1 u (by decide) hu); simpa [hl] using this
  · simp only [Lt, cons_single]
    have := single_S (2 :: u) 1 (uv_cons_ne1 2 u (by decide) hu); simpa [hl] using this

theorem nfv_S : ∀ w : Word3, nfv w ∈ S w.length
  | [] => single_S [] 1 trivial
  | a :: w => Lt_S a w.length (nfv_S w)

theorem nfv_uv : ∀ w : Word3, IsUVFree w → nfv w = Finsupp.single w 1
  | [], _ => rfl
  | a :: w, hw => by
    have ih := nfv_uv w (uv_tail a w hw)
    simp only [nfv, ih]
    fin_cases a
    · simp only [Lt, L0_single]
      cases w with
      | nil => simp [f0]
      | cons b r =>
        fin_cases b
        · simp [f0]
        · exact absurd ⟨rfl, rfl⟩ hw.1
        · simp [f0]
    · simp [Lt, cons_single]
    · simp [Lt, cons_single]

theorem part1a : ∃ nf : Word3 → Word3 → ℚ,
        (∀ w u, nf w u ≠ 0 → IsUVFree u ∧ u.length = w.length) ∧
        (∀ w, IsUVFree w → ∀ u, nf w u = if u = w then 1 else 0) ∧
        (∀ p s u, nf (p ++ [0, 1] ++ s) u + nf (p ++ [1, 0] ++ s) u +
            2 * nf (p ++ [2, 2] ++ s) u = 0) := by
  refine ⟨fun w u => nfv w u, ?_, ?_, ?_⟩
  · intro w u h
    have := nfv_S w
    unfold S at this
    rw [Finsupp.mem_supported] at this
    exact this (Finsupp.mem_support_iff.mpr h)
  · intro w hw u
    show nfv w u = _
    rw [nfv_uv w hw, Finsupp.single_apply]
    by_cases h : u = w
    · subst h; simp
    · rw [if_neg (Ne.symm h), if_neg h]
  · intro p s u
    simp only [List.append_assoc, nfv_append]
    have h := congrArg (fun x => (p.foldr (fun a x => Lt a x) x) u) (rel_op (nfv s))
    simp only [foldr_add, foldr_smul, foldr_zero, Finsupp.add_apply, Finsupp.smul_apply,
      Finsupp.coe_zero, Pi.zero_apply, smul_eq_mul] at h
    simp only [List.foldr_cons, List.foldr_nil]
    exact h


def gfun (w : Word3) : List Word3 :=
  match w with
  | 1 :: _ => [1 :: w, 2 :: w]
  | _ => [0 :: w, 1 :: w, 2 :: w]

theorem uvf_succ (n : ℕ) : uvFreeWords (n + 1) = (uvFreeWords n).flatMap gfun := rfl

theorem uv_cons_iff (a : Fin 3) (v : Word3) :
    IsUVFree (a :: v) ↔ IsUVFree v ∧ ¬(a = 0 ∧ v.head? = some 1) := by
  cases v with
  | nil => simp [IsUVFree]
  | cons b r =>
    simp only [IsUVFree, List.head?_cons, Option.some.injEq]
    tauto

theorem mem_gfun_cons (a : Fin 3) (v : Word3) :
    (a :: v) ∈ gfun v ↔ ¬(a = 0 ∧ v.head? = some 1) := by
  cases v with
  | nil => fin_cases a <;> simp [gfun]
  | cons b r => fin_cases a <;> fin_cases b <;> simp [gfun]

theorem mem_gfun' (v : Word3) : ∀ y ∈ gfun v, ∃ a, y = a :: v := by
  cases v with
  | nil => simp [gfun]
  | cons b r => fin_cases b <;> simp [gfun]

theorem mem_gfun (x v : Word3) (h : x ∈ gfun v) : ∃ a, x = a :: v := mem_gfun' v x h

theorem gfun_nodup (v : Word3) : (gfun v).Nodup := by
  cases v with
  | nil => simp [gfun]
  | cons b r => fin_cases b <;> simp [gfun]

def q1 (w : Word3) : Bool := w.head? == some 1

theorem gfun_count (v : Word3) :
    (gfun v).length + (if q1 v then 1 else 0) = 3 ∧ (gfun v).countP q1 = 1 := by
  cases v with
  | nil => simp [gfun, q1]
  | cons b r => fin_cases b <;> simp [gfun, q1]

theorem flat_count (l : List Word3) :
    (l.flatMap gfun).length + l.countP q1 = 3 * l.length ∧
      (l.flatMap gfun).countP q1 = l.length := by
  induction l with
  | nil => simp
  | cons v l ih =>
    obtain ⟨h1, h2⟩ := gfun_count v
    simp only [List.flatMap_cons, List.length_append, List.countP_append, List.countP_cons,
      List.length_cons] at *
    constructor
    · split_ifs at h1 ⊢ <;> simp at * <;> omega
    · omega

theorem part1b (n : ℕ) : (uvFreeWords n).Nodup ∧
        (∀ w : Word3, w ∈ uvFreeWords n ↔ w.length = n ∧ IsUVFree w) ∧
        (uvFreeWords n).length = hilbLoop n := by
  have hmem : ∀ n, ∀ w : Word3, w ∈ uvFreeWords n ↔ w.length = n ∧ IsUVFree w := by
    intro n
    induction n with
    | zero =>
      intro w; cases w <;> simp [uvFreeWords, IsUVFree]
    | succ n ih =>
      intro w
      rw [uvf_succ, List.mem_flatMap]
      constructor
      · rintro ⟨v, hv, hw⟩
        obtain ⟨a, rfl⟩ := mem_gfun w v hw
        rw [ih] at hv
        rw [mem_gfun_cons] at hw
        exact ⟨by simp [hv.1], (uv_cons_iff a v).2 ⟨hv.2, hw⟩⟩
      · intro ⟨hl, hu⟩
        cases w with
        | nil => simp at hl
        | cons a v =>
          rw [uv_cons_iff] at hu
          exact ⟨v, (ih v).2 ⟨by simpa using hl, hu.1⟩, (mem_gfun_cons a v).2 hu.2⟩
  have hnd : ∀ n, (uvFreeWords n).Nodup := by
    intro n
    induction n with
    | zero => simp [uvFreeWords]
    | succ n ih =>
      rw [uvf_succ, List.nodup_flatMap]
      refine ⟨fun v _ => gfun_nodup v, ?_⟩
      refine ih.pairwise_of_forall_ne fun a _ b _ hab => ?_
      show List.Disjoint (gfun a) (gfun b)
      intro x hxa hxb
      obtain ⟨c, rfl⟩ := mem_gfun x a hxa
      obtain ⟨d, hd⟩ := mem_gfun _ b hxb
      exact hab (List.cons.inj hd).2
  have hlen : ∀ n, (uvFreeWords (n + 2)).length = 3 * (uvFreeWords (n + 1)).length -
      (uvFreeWords n).length := by
    intro n
    have h1 := (flat_count (uvFreeWords (n + 1))).1
    have h2 : (uvFreeWords (n + 1)).countP q1 = (uvFreeWords n).length := by
      rw [uvf_succ n]; exact (flat_count (uvFreeWords n)).2
    show (List.flatMap gfun (uvFreeWords (n + 1))).length = _
    omega
  have hT : ∀ n, (uvFreeWords n).length = hilbLoop n ∧
      (uvFreeWords (n + 1)).length = hilbLoop (n + 1) := by
    intro n
    induction n with
    | zero => exact ⟨rfl, rfl⟩
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      rw [hlen, ih.1, ih.2]
      rfl
  exact ⟨hnd n, hmem n, (hT n).1⟩

end X150W2b

namespace X150W2c
open OMA.S_mo_469580

theorem h_mono : ∀ n, hilbLoop n ≤ hilbLoop (n + 1) ∧ hilbLoop (n + 1) ≤ hilbLoop (n + 2)
  | 0 => by decide
  | n + 1 => by
    have ih := h_mono n
    refine ⟨ih.2, ?_⟩
    show hilbLoop (n + 2) ≤ 3 * hilbLoop (n + 2) - hilbLoop (n + 1)
    omega

theorem L_mono : ∀ n, lucas2 n ≤ lucas2 (n + 1) ∧ lucas2 (n + 1) ≤ lucas2 (n + 2)
  | 0 => by decide
  | n + 1 => by
    have ih := L_mono n
    refine ⟨ih.2, ?_⟩
    show lucas2 (n + 2) ≤ 3 * lucas2 (n + 2) - lucas2 (n + 1)
    omega

theorem hZ (n : ℕ) : (hilbLoop (n + 2) : ℤ) = 3 * hilbLoop (n + 1) - hilbLoop n := by
  have := (h_mono n).1
  show ((3 * hilbLoop (n + 1) - hilbLoop n : ℕ) : ℤ) = _
  rw [Nat.cast_sub (by omega)]; push_cast; ring

theorem LZ (n : ℕ) : (lucas2 (n + 2) : ℤ) = 3 * lucas2 (n + 1) - lucas2 n := by
  have := (L_mono n).1
  show ((3 * lucas2 (n + 1) - lucas2 n : ℕ) : ℤ) = _
  rw [Nat.cast_sub (by omega)]; push_cast; ring

def Ssum (m : ℕ) : ℤ := ∑ j ∈ Finset.range m, (lucas2 (m - j) : ℤ) * hilbLoop j

theorem Ssum_rec (m : ℕ) : Ssum (m + 2) = 3 * Ssum (m + 1) - Ssum m - 2 * hilbLoop m +
    3 * hilbLoop (m + 1) := by
  have e1 : Ssum (m + 2) = ∑ j ∈ Finset.range (m + 1), (lucas2 (m + 2 - j) : ℤ) * hilbLoop j +
      3 * hilbLoop (m + 1) := by
    rw [Ssum, Finset.sum_range_succ]
    congr 1
    rw [show m + 2 - (m + 1) = 1 by omega]; rfl
  have e2 : ∑ j ∈ Finset.range (m + 1), (lucas2 (m + 2 - j) : ℤ) * hilbLoop j =
      ∑ j ∈ Finset.range (m + 1), (3 * (lucas2 (m + 1 - j) : ℤ) * hilbLoop j -
        (lucas2 (m - j) : ℤ) * hilbLoop j) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    rw [show m + 2 - j = (m - j) + 2 by omega, show m + 1 - j = (m - j) + 1 by omega, LZ]
    ring
  have e3 : ∑ j ∈ Finset.range (m + 1), (lucas2 (m - j) : ℤ) * hilbLoop j =
      Ssum m + 2 * hilbLoop m := by
    rw [Ssum, Finset.sum_range_succ, Nat.sub_self]; rfl
  have e4 : ∑ x ∈ Finset.range (m + 1), 3 * (lucas2 (m + 1 - x) : ℤ) * hilbLoop x =
      3 * Ssum (m + 1) := by
    rw [Ssum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  rw [e1, e2, Finset.sum_sub_distrib, e3, e4]
  ring

theorem Ssum_eq : ∀ m : ℕ, (m : ℤ) * hilbLoop m = Ssum m ∧
    ((m + 1 : ℕ) : ℤ) * hilbLoop (m + 1) = Ssum (m + 1)
  | 0 => by refine ⟨by simp [Ssum], ?_⟩; simp [Ssum]; rfl
  | m + 1 => by
    have ih := Ssum_eq m
    refine ⟨ih.2, ?_⟩
    rw [Ssum_rec, ← ih.1, ← ih.2, hZ]
    push_cast
    ring

theorem part2a (m : ℕ) (hm : 1 ≤ m) :
    (m : ℤ) * (hilbLoop m : ℤ) =
      ∑ k ∈ Finset.Icc 1 m, (lucas2 k : ℤ) * (hilbLoop (m - k) : ℤ) := by
  rw [(Ssum_eq m).1, Ssum]
  rw [← Finset.sum_range_reflect]
  have : Finset.Icc 1 m = Finset.Ico 1 (m + 1) := rfl
  rw [this, Finset.sum_Ico_eq_sum_range, show m + 1 - 1 = m by omega]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [show m - (m - 1 - i) = 1 + i by omega, show m - 1 - i = m - (1 + i) by omega]

theorem sgn (m d : ℕ) (h : d ≤ m) : (-1 : ℚ) ^ (m - d) = (-1) ^ m * (-1) ^ d := by
  have : (-1 : ℚ) ^ m * (-1) ^ d = (-1) ^ (m - d) * (-1) ^ (d + d) := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  rw [this, Even.neg_one_pow ⟨d, rfl⟩, mul_one]

theorem sq1 (m : ℕ) : (-1 : ℚ) ^ m * (-1) ^ m = 1 := by
  rw [← pow_add, Even.neg_one_pow ⟨m, rfl⟩]

theorem part2b (b : ℕ → ℚ) :
    (∀ m : ℕ, 1 ≤ m →
          ∑ d ∈ Nat.divisors m, (-1 : ℚ) ^ (m - d) * (d : ℚ) * b d = (lucas2 m : ℚ)) ↔
        (∀ n : ℕ, 1 ≤ n → b n = sullivanGen n) := by
  have k1 : (∀ m : ℕ, 1 ≤ m →
          ∑ d ∈ Nat.divisors m, (-1 : ℚ) ^ (m - d) * (d : ℚ) * b d = (lucas2 m : ℚ)) ↔
      (∀ m > 0, ∑ d ∈ Nat.divisors m, (-1 : ℚ) ^ d * d * b d = (-1) ^ m * lucas2 m) := by
    refine forall_congr' fun m => imp_congr Iff.rfl ?_
    have e : ∑ d ∈ Nat.divisors m, (-1 : ℚ) ^ (m - d) * (d : ℚ) * b d =
        (-1) ^ m * ∑ d ∈ Nat.divisors m, (-1 : ℚ) ^ d * d * b d := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [sgn m d (Nat.divisor_le hd)]; ring
    rw [e]
    constructor
    · intro h; rw [← h, ← mul_assoc, sq1, one_mul]
    · intro h; rw [h, ← mul_assoc, sq1, one_mul]
  rw [k1, ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq]
  refine forall_congr' fun n => ?_
  constructor
  · intro h hn
    have h := h hn
    rw [Nat.sum_divisorsAntidiagonal' (fun x y => ((ArithmeticFunction.moebius x : ℤ) : ℚ) *
      ((-1) ^ y * (lucas2 y : ℚ)))] at h
    unfold sullivanGen
    have e : ∑ d ∈ Nat.divisors n, ((ArithmeticFunction.moebius (n / d) : ℤ) : ℚ) *
        (-1 : ℚ) ^ (n - d) * (lucas2 d : ℚ) =
        (-1) ^ n * ∑ d ∈ Nat.divisors n, ((ArithmeticFunction.moebius (n / d) : ℤ) : ℚ) *
          ((-1) ^ d * (lucas2 d : ℚ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [sgn n d (Nat.divisor_le hd)]; ring
    rw [e, h]
    have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    field_simp
    linear_combination (-(b n)) * sq1 n
  · intro h hn
    have h := h hn
    rw [Nat.sum_divisorsAntidiagonal' (fun x y => ((ArithmeticFunction.moebius x : ℤ) : ℚ) *
      ((-1) ^ y * (lucas2 y : ℚ)))]
    unfold sullivanGen at h
    have e : ∑ d ∈ Nat.divisors n, ((ArithmeticFunction.moebius (n / d) : ℤ) : ℚ) *
        (-1 : ℚ) ^ (n - d) * (lucas2 d : ℚ) =
        (-1) ^ n * ∑ d ∈ Nat.divisors n, ((ArithmeticFunction.moebius (n / d) : ℤ) : ℚ) *
          ((-1) ^ d * (lucas2 d : ℚ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [sgn n d (Nat.divisor_le hd)]; ring
    rw [e] at h
    have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    rw [h]
    field_simp
    linear_combination (-(∑ x ∈ n.divisors, ((ArithmeticFunction.moebius (n / x) : ℤ) : ℚ) *
      (-1) ^ x * (lucas2 x : ℚ))) * sq1 n

theorem mu4 : ArithmeticFunction.moebius 4 = 0 := by
  rw [show (4 : ℕ) = 2 ^ 2 by rfl, ArithmeticFunction.moebius_apply_prime_pow Nat.prime_two (by norm_num)]
  rfl

theorem mu6 : ArithmeticFunction.moebius 6 = 1 := by
  rw [show (6 : ℕ) = 2 * 3 by rfl, ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime
    (by norm_num), ArithmeticFunction.moebius_apply_prime Nat.prime_two,
    ArithmeticFunction.moebius_apply_prime Nat.prime_three]
  rfl

theorem part2c : sullivanGen 1 = 3 ∧ sullivanGen 2 = 5 ∧ sullivanGen 3 = 5 ∧
      sullivanGen 4 = 10 ∧ sullivanGen 5 = 24 ∧ sullivanGen 6 = 55 := by
  have d2 : Nat.divisors 2 = {1, 2} := by decide
  have d3 : Nat.divisors 3 = {1, 3} := by decide
  have d4 : Nat.divisors 4 = {1, 2, 4} := by decide
  have d5 : Nat.divisors 5 = {1, 5} := by decide
  have d6 : Nat.divisors 6 = {1, 2, 3, 6} := by decide
  have m2 := ArithmeticFunction.moebius_apply_prime Nat.prime_two
  have m3 := ArithmeticFunction.moebius_apply_prime Nat.prime_three
  have m5 := ArithmeticFunction.moebius_apply_prime Nat.prime_five
  have l1 : lucas2 1 = 3 := rfl
  have l2 : lucas2 2 = 7 := rfl
  have l3 : lucas2 3 = 18 := rfl
  have l4 : lucas2 4 = 47 := rfl
  have l5 : lucas2 5 = 123 := rfl
  have l6 : lucas2 6 = 322 := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [sullivanGen, d2, d3, d4, d5, d6, m2, m3, m5, mu4, mu6, l1, l2, l3, l4, l5, l6] <;>
    norm_num


theorem s5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)

theorem phi_ge : (1.6 : ℝ) ≤ phi := by
  have : (2.2 : ℝ) ≤ Real.sqrt 5 := Real.le_sqrt_of_sq_le (by norm_num)
  unfold phi; linarith

theorem phi_gt1 : 1 < phi := by have := phi_ge; linarith

theorem phi_pos : 0 < phi := by have := phi_ge; linarith

theorem phi2 : phi ^ 2 = (3 + Real.sqrt 5) / 2 := by
  unfold phi; have := s5; nlinarith

theorem phi2inv : (phi ^ 2)⁻¹ = (3 - Real.sqrt 5) / 2 := by
  rw [phi2]
  have := s5
  symm
  apply eq_inv_of_mul_eq_one_left
  nlinarith

theorem LR (n : ℕ) : (lucas2 (n + 2) : ℝ) = 3 * lucas2 (n + 1) - lucas2 n := by
  have := LZ n
  exact_mod_cast this

theorem binet_xy : ∀ n : ℕ, (lucas2 n : ℝ) = (phi ^ 2) ^ n + ((phi ^ 2)⁻¹) ^ n ∧
    (lucas2 (n + 1) : ℝ) = (phi ^ 2) ^ (n + 1) + ((phi ^ 2)⁻¹) ^ (n + 1)
  | 0 => by
    refine ⟨by norm_num [lucas2], ?_⟩
    rw [phi2inv, phi2]; norm_num [lucas2]; ring
  | n + 1 => by
    have ih := binet_xy n
    refine ⟨ih.2, ?_⟩
    rw [LR, ih.1, ih.2]
    have hx2 : (phi ^ 2) ^ 2 = 3 * phi ^ 2 - 1 := by rw [phi2]; have := s5; ring_nf; nlinarith
    have hy2 : ((phi ^ 2)⁻¹) ^ 2 = 3 * (phi ^ 2)⁻¹ - 1 := by
      rw [phi2inv]; have := s5; ring_nf; nlinarith
    linear_combination (-((phi ^ 2) ^ n)) * hx2 - (((phi ^ 2)⁻¹) ^ n) * hy2

theorem binet (n : ℕ) : (lucas2 n : ℝ) = phi ^ (2 * n) + (phi ^ (2 * n))⁻¹ := by
  rw [(binet_xy n).1, pow_mul, inv_pow]

theorem part3a (n : ℕ) : (lucas2 n : ℝ) = phi ^ (2 * n) + (phi ^ (2 * n))⁻¹ := binet n

theorem nA (n : ℕ) (hn : 1 ≤ n) : (n : ℝ) * (sullivanGen n : ℝ) =
    (lucas2 n : ℝ) + ∑ d ∈ Nat.properDivisors n, ((ArithmeticFunction.moebius (n / d) : ℤ) : ℝ) *
      (-1 : ℝ) ^ (n - d) * (lucas2 d : ℝ) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  unfold sullivanGen
  push_cast
  rw [mul_div_cancel₀ _ hn', ← Nat.cons_self_properDivisors (show n ≠ 0 by omega),
    Finset.sum_cons]
  simp [Nat.div_self (show 0 < n by omega)]

theorem card_pd (n : ℕ) : ((Nat.properDivisors n).card : ℝ) ≤ (n : ℝ) / 2 := by
  have hsub : Nat.properDivisors n ⊆ Finset.Icc 1 (n / 2) := by
    intro d hd
    rw [Nat.mem_properDivisors] at hd
    obtain ⟨⟨k, hk⟩, hlt⟩ := hd
    rw [Finset.mem_Icc]
    have hk2 : 2 ≤ k := by
      rcases Nat.lt_or_ge k 2 with h | h
      · interval_cases k <;> simp_all
      · exact h
    constructor
    · rcases Nat.eq_zero_or_pos d with h | h
      · subst h; simp at hk; omega
      · exact h
    · rw [Nat.le_div_iff_mul_le (by norm_num)]
      rw [hk]; nlinarith
  have := Finset.card_le_card hsub
  rw [Nat.card_Icc] at this
  calc ((Nat.properDivisors n).card : ℝ) ≤ ((n / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega)
    _ ≤ _ := Nat.cast_div_le

theorem L_le (d n : ℕ) (h : 2 * d ≤ n) : (lucas2 d : ℝ) ≤ phi ^ n + 1 := by
  rw [part3a]
  have h1 : phi ^ (2 * d) ≤ phi ^ n := pow_le_pow_right₀ phi_gt1.le h
  have h2 : (phi ^ (2 * d))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ phi_gt1.le)
  linarith

theorem part3b (n : ℕ) (hn : 1 ≤ n) :
    |(n : ℝ) * (sullivanGen n : ℝ) - phi ^ (2 * n)| ≤ 1 + (n : ℝ) * phi ^ n := by
  rw [nA n hn, part3a]
  set R := ∑ d ∈ Nat.properDivisors n, ((ArithmeticFunction.moebius (n / d) : ℤ) : ℝ) *
      (-1 : ℝ) ^ (n - d) * (lucas2 d : ℝ)
  have hR : |R| ≤ (n : ℝ) / 2 * (phi ^ n + 1) := by
    calc |R| ≤ ∑ d ∈ Nat.properDivisors n, |((ArithmeticFunction.moebius (n / d) : ℤ) : ℝ) *
          (-1 : ℝ) ^ (n - d) * (lucas2 d : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ d ∈ Nat.properDivisors n, (phi ^ n + 1) := by
          refine Finset.sum_le_sum fun d hd => ?_
          rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one]
          have hmu : |((ArithmeticFunction.moebius (n / d) : ℤ) : ℝ)| ≤ 1 := by
            have := ArithmeticFunction.abs_moebius_le_one (n := n / d)
            rw [← Int.cast_abs]; exact_mod_cast this
          have h2d : 2 * d ≤ n := by
            rw [Nat.mem_properDivisors] at hd
            obtain ⟨⟨k, hk⟩, hlt⟩ := hd
            have hk2 : 2 ≤ k := by
              rcases Nat.lt_or_ge k 2 with h | h
              · interval_cases k <;> simp_all
              · exact h
            rw [hk]; nlinarith
          have hL := L_le d n h2d
          rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ lucas2 d)]
          have hL0 : (0 : ℝ) ≤ lucas2 d := by positivity
          nlinarith [abs_nonneg ((ArithmeticFunction.moebius (n / d) : ℤ) : ℝ)]
      _ = (Nat.properDivisors n).card * (phi ^ n + 1) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (n : ℝ) / 2 * (phi ^ n + 1) := by
          have : 0 ≤ phi ^ n + 1 := by have := pow_pos phi_pos n; linarith
          exact mul_le_mul_of_nonneg_right (card_pd n) this
  have hX : 1 ≤ phi ^ n := one_le_pow₀ phi_gt1.le
  have hinv : 0 < (phi ^ (2 * n))⁻¹ := inv_pos.2 (pow_pos phi_pos _)
  have hinv1 : (phi ^ (2 * n))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ phi_gt1.le)
  have hn0 : (0 : ℝ) ≤ n := by positivity
  rw [abs_le] at hR ⊢
  constructor <;> nlinarith

theorem phi_big : ∀ n : ℕ, 6 ≤ n → 2 * (n : ℝ) + 2 ≤ phi ^ n := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    have h := binet 3
    have : (lucas2 3 : ℝ) = 18 := by norm_num [lucas2]
    have hi : (phi ^ (2 * 3))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ phi_gt1.le)
    norm_num at h hi ⊢
    linarith
  | succ n hn ih =>
    have := phi_ge
    rw [pow_succ]
    push_cast
    have h0 : (0 : ℝ) ≤ n := by positivity
    have := mul_le_mul ih this (by norm_num) (le_trans (by positivity) ih)
    have : (6 : ℝ) ≤ n := by exact_mod_cast hn
    linarith

theorem phi2n_le (n : ℕ) : phi ^ (2 * n) ≤ lucas2 n := by
  rw [part3a]; have : 0 < (phi ^ (2 * n))⁻¹ := inv_pos.2 (pow_pos phi_pos _)
  linarith

theorem part3c (n : ℕ) (hn : 1 ≤ n) : phi ^ (2 * n) / (2 * (n : ℝ)) ≤ (sullivanGen n : ℝ) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rcases Nat.lt_or_ge n 6 with h | h
  · have hv := part2c
    have hl := phi2n_le n
    rw [div_le_iff₀ (by positivity)]
    interval_cases n <;> norm_num [lucas2] at hl ⊢ <;>
      [rw [hv.1]; rw [hv.2.1]; rw [hv.2.2.1]; rw [hv.2.2.2.1]; rw [hv.2.2.2.2.1]] <;>
      norm_num <;> linarith
  · have hb := part3b n hn
    have hbig := phi_big n h
    rw [abs_le] at hb
    rw [div_le_iff₀ (by positivity)]
    have e : phi ^ (2 * n) = phi ^ n * phi ^ n := by rw [two_mul, pow_add]
    rw [e] at hb ⊢
    nlinarith


theorem part4a (ε : ℝ) (hε : 0 < ε) : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 1 ≤ n →
        |(n : ℝ) * (sullivanGen n : ℝ) / phi ^ (2 * n) - 1| < ε := by
  have ht := tendsto_pow_const_div_const_pow_of_one_lt 1 phi_gt1
  have hev := (tendsto_order.1 ht).2 (ε / 2) (by linarith)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hev
  refine ⟨N, fun n hn h1 => ?_⟩
  have hb := part3b n h1
  have hX : 1 ≤ phi ^ n := one_le_pow₀ phi_gt1.le
  have hX0 : 0 < phi ^ n := pow_pos phi_pos n
  have e : phi ^ (2 * n) = phi ^ n * phi ^ n := by rw [two_mul, pow_add]
  have hq := hN n hn
  simp only [pow_one] at hq
  rw [div_lt_iff₀ hX0] at hq
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast h1
  rw [e] at hb ⊢
  have hXX : 0 < phi ^ n * phi ^ n := by positivity
  rw [show (n : ℝ) * (sullivanGen n : ℝ) / (phi ^ n * phi ^ n) - 1 =
    ((n : ℝ) * (sullivanGen n : ℝ) - phi ^ n * phi ^ n) / (phi ^ n * phi ^ n) by
      field_simp]
  rw [abs_div, abs_of_pos hXX, div_lt_iff₀ hXX]
  calc _ ≤ 1 + (n : ℝ) * phi ^ n := hb
    _ < ε * (phi ^ n * phi ^ n) := by nlinarith

theorem part4b (ε : ℝ) (hε : 0 < ε) (hε2 : ε < phi ^ 2) : ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        (phi ^ 2 - ε) ^ n ≤ (sullivanGen n : ℝ) ∧ (sullivanGen n : ℝ) ≤ (phi ^ 2 + ε) ^ n := by
  have hP : 0 < phi ^ 2 := pow_pos phi_pos 2
  set r := (phi ^ 2 - ε) / phi ^ 2 with hr
  set R := (phi ^ 2 + ε) / phi ^ 2 with hR
  have hr0 : 0 ≤ r := div_nonneg (by linarith) hP.le
  have hr1 : r < 1 := by rw [div_lt_one hP]; linarith
  have hR1 : 1 < R := by rw [one_lt_div hP]; linarith
  have ev1 := (tendsto_order.1 (tendsto_self_mul_const_pow_of_lt_one hr0 hr1)).2 (1 / 2)
    (by norm_num)
  have ev2 := Filter.tendsto_atTop.1 (tendsto_pow_atTop_atTop_of_one_lt hR1) 3
  obtain ⟨N1, hN1⟩ := Filter.eventually_atTop.1 ev1
  obtain ⟨N2, hN2⟩ := Filter.eventually_atTop.1 ev2
  refine ⟨max 1 (max N1 N2), fun n hn => ?_⟩
  have h1 : 1 ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : n ≥ N1 := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn2 : n ≥ N2 := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hq1 := hN1 n hn1
  have hq2 := hN2 n hn2
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast h1
  have e2 : phi ^ (2 * n) = (phi ^ 2) ^ n := pow_mul _ _ _
  constructor
  · have hc := part3c n h1
    have : (phi ^ 2 - ε) ^ n = r ^ n * phi ^ (2 * n) := by
      rw [e2, ← mul_pow, hr, div_mul_cancel₀ _ hP.ne']
    rw [this]
    refine le_trans ?_ hc
    rw [le_div_iff₀ (by positivity)]
    have hpp : 0 < phi ^ (2 * n) := pow_pos phi_pos _
    nlinarith
  · have hb := part3b n h1
    rw [abs_le] at hb
    have : (phi ^ 2 + ε) ^ n = R ^ n * phi ^ (2 * n) := by
      rw [e2, ← mul_pow, hR, div_mul_cancel₀ _ hP.ne']
    rw [this]
    have hX : 1 ≤ phi ^ n := one_le_pow₀ phi_gt1.le
    have e : phi ^ (2 * n) = phi ^ n * phi ^ n := by rw [two_mul, pow_add]
    rw [e] at hb ⊢
    have hle : (n : ℝ) * sullivanGen n ≤ (n : ℝ) * (3 * (phi ^ n * phi ^ n)) := by nlinarith
    have hle' := le_of_mul_le_mul_left hle (by linarith)
    have hpp : 0 < phi ^ n * phi ^ n := by positivity
    nlinarith

theorem part3and4 :
    ((∀ n : ℕ, (lucas2 n : ℝ) = phi ^ (2 * n) + (phi ^ (2 * n))⁻¹) ∧
     (∀ n : ℕ, 1 ≤ n →
        |(n : ℝ) * (sullivanGen n : ℝ) - phi ^ (2 * n)| ≤ 1 + (n : ℝ) * phi ^ n) ∧
     (∀ n : ℕ, 1 ≤ n → phi ^ (2 * n) / (2 * (n : ℝ)) ≤ (sullivanGen n : ℝ))) ∧
    ((∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 1 ≤ n →
        |(n : ℝ) * (sullivanGen n : ℝ) / phi ^ (2 * n) - 1| < ε) ∧
     (∀ ε : ℝ, 0 < ε → ε < phi ^ 2 → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        (phi ^ 2 - ε) ^ n ≤ (sullivanGen n : ℝ) ∧ (sullivanGen n : ℝ) ≤ (phi ^ 2 + ε) ^ n)) :=
  ⟨⟨part3a, part3b, part3c⟩, ⟨part4a, part4b⟩⟩

end X150W2c

theorem OMA.solution : type_of% @OMA.S_mo_469580.main :=
  ⟨⟨X150W2b.part1a, X150W2b.part1b⟩, ⟨X150W2c.part2a, X150W2c.part2b, X150W2c.part2c⟩,
    X150W2c.part3and4⟩
