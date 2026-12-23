import OMAStatements.S_mo_360060

namespace MO360060

open OMA.S_mo_360060
open scoped Ordinal

universe u

theorem stage_nat {R : Type u} [Ring R] (s : R)
    (M : ModuleCat.{u} Rᵐᵒᵖ) (n : ℕ) :
    stage s M (n : Ordinal) = Set.range (fun x : M => MulOpposite.op (s ^ n) • x) := by
  induction n with
  | zero => simp [stage]
  | succ n ih =>
    rw [Nat.cast_succ, stage, Ordinal.limitRecOn_add_one, ← stage, ih,
      ← Set.range_comp, pow_succ]
    simp only [Function.comp_def, MulOpposite.op_mul, mul_smul]

theorem stage_omega {R : Type u} [Ring R] (s : R)
    (M : ModuleCat.{u} Rᵐᵒᵖ) :
    stage s M Ordinal.omega0 =
      {y | ∀ n : ℕ, y ∈ Set.range (fun x : M => MulOpposite.op (s ^ n) • x)} := by
  ext y
  rw [stage, Ordinal.limitRecOn_limit _ _ _ _ Ordinal.isSuccLimit_omega0]
  constructor
  · intro h n
    rw [← stage_nat]
    exact h n (Ordinal.natCast_lt_omega0 n)
  · intro h a ha
    obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp ha
    change y ∈ stage s M (n : Ordinal)
    rw [stage_nat]
    exact h n

theorem stable_at_omega {R : Type u} [Ring R] (s t : R)
    (hst : s * t * s = s)
    (lift : ∀ n : ℕ, ∃ u : R, s ^ (n + 1) * t = u * s ^ n)
    (M : ModuleCat.{u} Rᵐᵒᵖ) :
    stage s M Ordinal.omega0 = stage s M (Ordinal.omega0 + 1) := by
  have step : stage s M (Ordinal.omega0 + 1) =
      (fun x : M => MulOpposite.op s • x) '' stage s M Ordinal.omega0 := by
    conv_lhs => rw [stage, Ordinal.limitRecOn_add_one]
    rfl
  rw [step, stage_omega]
  ext y
  constructor
  · intro hy
    refine ⟨MulOpposite.op t • y, ?_, ?_⟩
    · intro n
      obtain ⟨x, hx⟩ := hy (n + 1)
      obtain ⟨a, ha⟩ := lift n
      refine ⟨MulOpposite.op a • x, ?_⟩
      change MulOpposite.op (s ^ n) • (MulOpposite.op a • x) = MulOpposite.op t • y
      change MulOpposite.op (s ^ (n + 1)) • x = y at hx
      rw [← hx, ← mul_smul, ← MulOpposite.op_mul, ← mul_smul,
        ← MulOpposite.op_mul, ha]
    · obtain ⟨x, hx⟩ := hy 1
      change MulOpposite.op (s ^ 1) • x = y at hx
      rw [pow_one] at hx
      change MulOpposite.op s • (MulOpposite.op t • y) = y
      rw [← hx, ← mul_smul, ← MulOpposite.op_mul, ← mul_smul,
        ← MulOpposite.op_mul, ← mul_assoc, hst]
  · rintro ⟨x, hx, rfl⟩ n
    cases n with
    | zero => exact ⟨MulOpposite.op s • x, by simp⟩
    | succ n =>
      obtain ⟨z, rfl⟩ := hx n
      refine ⟨z, ?_⟩
      change MulOpposite.op (s ^ (n + 1)) • z =
        MulOpposite.op s • (MulOpposite.op (s ^ n) • z)
      rw [pow_succ, MulOpposite.op_mul, mul_smul]

end MO360060

namespace MO360060

universe u v

section
variable {K : Type u} [Field K] {V : Type v} [AddCommGroup V] [Module K V]

theorem section_between (f : V →ₗ[K] V) (A B : Submodule K V) (h : A.map f = B) :
    ∃ g : V →ₗ[K] V, ∀ y ∈ B, g y ∈ A ∧ f (g y) = y := by
  let F : A →ₗ[K] B := (f.comp A.subtype).codRestrict B (fun x =>
    h ▸ Submodule.mem_map_of_mem x.property)
  have surj : Function.Surjective F := by
    intro y
    have hy : (y : V) ∈ A.map f := h.symm ▸ y.property
    obtain ⟨x, hx, hxy⟩ := Submodule.mem_map.mp hy
    exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
  obtain ⟨G, hG⟩ := F.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr surj)
  obtain ⟨C, hC⟩ := B.exists_isCompl
  let p := B.projectionOnto C hC
  refine ⟨A.subtype.comp (G.comp p), ?_⟩
  intro y hy
  have hp : p y = ⟨y, hy⟩ := Submodule.projectionOnto_apply_left hC ⟨y, hy⟩
  exact ⟨(G (p y)).property, by
    change (F (G (p y)) : V) = y
    have hinv := LinearMap.congr_fun hG (p y)
    change F (G (p y)) = p y at hinv
    rw [hinv, hp]⟩

theorem filtered_section (f : V →ₗ[K] V) (W : ℕ → Submodule K V)
    (step : ∀ n, (W n).map f = W (n + 1))
    (desc : ∀ n, W (n + 1) ≤ W n)
    (N : ℕ) (stable : W (N + 1) = W N) :
    ∃ g : V →ₗ[K] V, ∀ n y, y ∈ W (n + 1) → g y ∈ W n ∧ f (g y) = y := by
  have const : ∀ j : ℕ, W (N + j) = W N := by
    intro j
    induction j with
    | zero => rfl
    | succ j =>
      rw [Nat.add_succ, ← step, ‹W (N + j) = W N›, step, stable]
  have atLeast : ∀ n, N ≤ n → W n = W N := by
    intro n hn
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
    exact const j
  have fromStable : ∃ g : V →ₗ[K] V, ∀ n ≥ N, ∀ y ∈ W (n + 1),
      g y ∈ W n ∧ f (g y) = y := by
    obtain ⟨g, hg⟩ := section_between f (W N) (W N) ((step N).trans stable)
    refine ⟨g, ?_⟩
    intro n hn
    rw [atLeast n hn, atLeast (n + 1) (by omega)]
    exact hg
  have extend (k : ℕ) (ih : ∃ g : V →ₗ[K] V, ∀ n ≥ k + 1, ∀ y ∈ W (n + 1),
      g y ∈ W n ∧ f (g y) = y) :
      ∃ g : V →ₗ[K] V, ∀ n ≥ k, ∀ y ∈ W (n + 1), g y ∈ W n ∧ f (g y) = y := by
    obtain ⟨g, hg⟩ := ih
    obtain ⟨h, hh⟩ := section_between f (W k) (W (k + 1)) (step k)
    obtain ⟨C, hC⟩ := (W (k + 2)).exists_isCompl
    let p : V →ₗ[K] V := (W (k + 2)).projection C hC
    have p_mem (y : V) : p y ∈ W (k + 2) := Submodule.projection_apply_mem hC y
    have p_fix {y : V} (hy : y ∈ W (k + 2)) : p y = y :=
      Submodule.projection_apply_left hC ⟨y, hy⟩
    let new : V →ₗ[K] V := g.comp p + h.comp (LinearMap.id - p)
    have new_eq {y : V} (hy : y ∈ W (k + 2)) : new y = g y := by
      simp [new, p_fix hy]
    refine ⟨new, ?_⟩
    intro n hn y hy
    by_cases hnk : n = k
    · subst n
      obtain ⟨hg_mem, hg_eq⟩ := hg (k+1) le_rfl (p y) (p_mem y)
      have hd : y - p y ∈ W (k + 1) := (W (k+1)).sub_mem hy (desc (k+1) (p_mem y))
      obtain ⟨hh_mem, hh_eq⟩ := hh _ hd
      change g (p y) + h (y - p y) ∈ W k ∧ f (g (p y) + h (y - p y)) = y
      exact ⟨(W k).add_mem (desc k hg_mem) hh_mem, by rw [map_add, hg_eq, hh_eq]; abel⟩
    · have hkn : k + 1 ≤ n := by omega
      have anti : Antitone W := antitone_nat_of_succ_le desc
      rw [new_eq (anti (by omega : k + 2 ≤ n + 1) hy)]
      exact hg n hkn y hy
  have all : ∃ g : V →ₗ[K] V, ∀ n ≥ 0, ∀ y ∈ W (n + 1),
      g y ∈ W n ∧ f (g y) = y := by
    exact Nat.decreasingInduction (fun k _ hk => extend k hk) fromStable (Nat.zero_le N)
  obtain ⟨g, hg⟩ := all
  exact ⟨g, fun n => hg n (Nat.zero_le n)⟩

theorem endomorphism_section [Finite V] (f : Module.End K V) :
    ∃ g : Module.End K V, f * g * f = f ∧
      ∀ n : ℕ, ∃ a : Module.End K V, g * f ^ (n + 1) = f ^ n * a := by
  let W (n : ℕ) := LinearMap.range (f ^ n)
  have desc : Antitone W := (LinearMap.iterateRange f).monotone
  have step (n : ℕ) : (W n).map f = W (n + 1) :=
    (LinearMap.iterateRange_succ (f := f) (n := n)).symm
  let _ : Finite (Submodule K V) :=
    Finite.of_injective (fun p : Submodule K V => (p : Set V)) SetLike.coe_injective
  obtain ⟨N, hN⟩ := WellFoundedLT.antitone_chain_condition desc
  obtain ⟨g, hg⟩ := filtered_section f W step (fun n => desc (Nat.le_succ n))
    N (hN (N+1) (Nat.le_succ N)).symm
  refine ⟨g, ?_, ?_⟩
  · ext x
    change f (g (f x)) = f x
    exact (hg 0 (f x) ⟨x, by simp⟩).2
  · intro n
    let P : V →ₗ[K] W n := (f ^ n).rangeRestrict
    have surj : Function.Surjective P := by
      intro y
      obtain ⟨x, hx⟩ := y.property
      exact ⟨x, Subtype.ext hx⟩
    obtain ⟨G, hG⟩ := P.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr surj)
    let L : V →ₗ[K] W n := (g * f ^ (n+1)).codRestrict (W n) (fun x =>
      (hg n ((f ^ (n+1)) x) ⟨x, rfl⟩).1)
    refine ⟨G.comp L, ?_⟩
    ext x
    have eq := LinearMap.congr_fun hG (L x)
    exact (congrArg Subtype.val eq).symm

end
end MO360060

namespace MO360060

open OMA.S_mo_360060

universe u

abbrev V (d : ℕ) := Fin d → ULift.{u} (ZMod 2)
abbrev E (d : ℕ) := Module.End (ULift.{u} (ZMod 2)) (V.{u} d)
abbrev R := (∀ d : ℕ, E.{u} d)ᵐᵒᵖ

def shift (d : ℕ) : E.{u} d where
  toFun x i := if h : i.val + 1 < d then x ⟨i.val + 1, h⟩ else 0
  map_add' x y := by
    funext i
    dsimp
    split <;> first | rfl | simp
  map_smul' c x := by
    funext i
    dsimp
    split <;> first | rfl | simp

theorem shift_pow_apply (d k : ℕ) (x : V.{u} d) (i : Fin d) :
    (shift d ^ k) x i = if h : i.val + k < d then x ⟨i.val + k, h⟩ else 0 := by
  induction k generalizing i with
  | zero => simp [i.isLt]
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply]
    change (if h : i.val + 1 < d then (shift d ^ k) x ⟨i.val + 1, h⟩ else 0) = _
    split
    · rename_i h
      rw [ih]
      by_cases hk : i.val + (k + 1) < d
      · simp [hk, show i.val + 1 + k = i.val + (k + 1) by omega]
      · have hk' : ¬ i.val + 1 + k < d := by omega
        simp [hk, hk']
    · rename_i h
      have hk : ¬ i.val + (k + 1) < d := by omega
      simp [hk]

theorem infinite_rank : infiniteRegularRank R.{u} := by
  let s : R.{u} := MulOpposite.op shift
  refine ⟨s, fun n eq => ?_⟩
  have hm : s^n ∈ Set.range (fun x : R.{u} => x * s^(n+1)) := by
    rw [← eq]
    exact ⟨1, one_mul _⟩
  obtain ⟨a, ha⟩ := hm
  have hd : shift (n+1)^n = shift (n+1)^(n+1) * a.unop (n+1) := by
    have hh := congrArg (fun z : R.{u} => z.unop (n+1)) ha.symm
    simpa [s] using hh
  have ht := congrArg (fun f : E.{u} (n+1) => f (fun _ => 1) ⟨0, by omega⟩) hd
  simp only [Module.End.mul_apply, shift_pow_apply, Nat.zero_add] at ht
  simp at ht

def readFirst : E.{u} 2 where
  toFun x _ := x 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem noncommutative : ∃ a b : R.{u}, a * b ≠ b * a := by
  classical
  let a : R.{u} := MulOpposite.op shift
  let b : R.{u} := MulOpposite.op (fun d => if h : d = 2 then h.symm ▸ readFirst else 0)
  refine ⟨a, b, fun h => ?_⟩
  have hb : b.unop 2 = readFirst := by simp [b]
  have hh : readFirst * shift 2 = shift 2 * readFirst := by
    have he := congrArg (fun z : R.{u} => z.unop 2) h
    simpa [a, hb] using he
  have hval := congrArg (fun f : E.{u} 2 => f (fun _ => 1) 1) hh
  change (1 : ULift.{u} (ZMod 2)) = 0 at hval
  exact one_ne_zero hval

theorem not_unbounded : ¬ unboundedRanks R.{u} := by
  rintro ⟨s, hs⟩
  have sections (d : ℕ) := endomorphism_section (s.unop d)
  choose g h using sections
  let t : R.{u} := MulOpposite.op g
  have hst : s * t * s = s := by
    apply MulOpposite.unop_injective
    funext d
    change s.unop d * (g d * s.unop d) = s.unop d
    rw [← mul_assoc, (h d).1]
  have lift (n : ℕ) : ∃ a : R.{u}, s ^ (n + 1) * t = a * s ^ n := by
    choose a ha using fun d => (h d).2 n
    refine ⟨MulOpposite.op a, ?_⟩
    apply MulOpposite.unop_injective
    funext d
    simpa [t] using ha d
  obtain ⟨M, hM⟩ := hs Ordinal.omega0
  exact hM (stable_at_omega s t hst lift M)

end MO360060

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_360060.main) := by
  intro h
  exact MO360060.not_unbounded
    ((h MO360060.R).1 MO360060.noncommutative MO360060.infinite_rank)
