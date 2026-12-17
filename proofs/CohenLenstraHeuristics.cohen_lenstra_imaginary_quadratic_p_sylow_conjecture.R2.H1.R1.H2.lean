import OMAReductions.R_CohenLenstraHeuristics_cohen_lenstra_imaginary_quadratic_p_sylow_conjecture_R2_H1_R1
import Mathlib

/-!
# Proof of CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture.R2.H1.R1.H2

For a fixed finite abelian `p`-group `B`, decompose `Additive B` into a finite
product of cyclic `p`-groups `ZMod (p ^ (e i + 1))` with `e : Fin k -> Nat`
antitone. For any finite abelian source `A`, setting `N = 1 + sup e` and
`D = (Additive A ->+ ZMod (p ^ N))`, finite-group duality gives an explicit
bijection between surjections `Additive A ->+ B0` and injections `B0 ->+ D`,
while `|ker (p^j on D)| = |ker (p^j on A)| = T j` for all `j <= N`.
Induction on `k` counts injections `B0 ->+ G` for any finite `AddCommGroup G`
as `prod_{i < k} (|G[p^(e i + 1)]| - p^i * |G[p^(e i)]|)`.
-/

namespace CohenLenstraH2Proof

open scoped BigOperators

private def zmodAddEquivOfEq {m n : ℕ} (h : m = n) : ZMod m ≃+ ZMod n := by
  subst h
  exact AddEquiv.refl _

private lemma addMonoidHom_sum_apply {α β ι : Type*} [AddCommMonoid α] [AddCommMonoid β]
    (s : Finset ι) (f : ι → α →+ β) (a : α) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, AddMonoidHom.add_apply, ih]

private lemma addMonoidHom_nsmul_apply {α β : Type*} [AddCommMonoid α] [AddCommMonoid β]
    (n : ℕ) (f : α →+ β) (a : α) :
    (n • f) a = n • f a := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, succ_nsmul, AddMonoidHom.add_apply, ih]

private lemma nat_card_pi_fin {r : ℕ} (F : Fin r → Type*) [∀ i, Finite (F i)] :
    Nat.card ((i : Fin r) → F i) = ∏ i : Fin r, Nat.card (F i) := by
  classical
  haveI : ∀ i, Fintype (F i) := fun i => Fintype.ofFinite (F i)
  rw [Nat.card_eq_fintype_card, Fintype.card_pi]
  exact Finset.prod_congr rfl fun i _ => (Nat.card_eq_fintype_card).symm

private lemma nat_card_subtype_add_compl {α : Type*} [Finite α] (P : α → Prop) :
    Nat.card {x : α // ¬ P x} + Nat.card {x : α // P x} = Nat.card α := by
  classical
  haveI : Fintype α := Fintype.ofFinite α
  have e : {x : α // ¬ P x} ⊕ {x : α // P x} ≃ α :=
    { toFun := Sum.elim Subtype.val Subtype.val
      invFun := fun x => if h : P x then Sum.inr ⟨x, h⟩ else Sum.inl ⟨x, h⟩
      left_inv := fun s => by
        rcases s with ⟨x, hx⟩ | ⟨x, hx⟩
        · simp [hx]
        · simp [hx]
      right_inv := fun x => by
        by_cases h : P x <;> simp [h] }
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    ← Fintype.card_congr e, Fintype.card_sum]

private def kerNsmul (G : Type*) [AddCommGroup G] (m : ℕ) : AddSubgroup G :=
  (nsmulAddMonoidHom m : G →+ G).ker

private lemma mem_kerNsmul {G : Type*} [AddCommGroup G] {m : ℕ} {x : G} :
    x ∈ kerNsmul G m ↔ m • x = 0 := Iff.rfl

private lemma mul_nsmul_eq_zero {G : Type*} [AddCommGroup G] {n : ℕ} {y : G}
    (hy : n • y = 0) (k : ℕ) : (n * k) • y = 0 := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ, add_nsmul, ih, hy, zero_add]

private lemma mul_nsmul_assoc {G : Type*} [AddCommGroup G] (a b : ℕ) (y : G) :
    (a * b) • y = a • (b • y) := by
  induction a with
  | zero => simp
  | succ a ih => rw [Nat.succ_mul, add_nsmul, succ_nsmul, ih]

private lemma nsmul_zmod_val_add {G : Type*} [AddCommGroup G] {n : ℕ} [NeZero n]
    {y : G} (hy : n • y = 0) (a b : ZMod n) :
    (a + b).val • y = a.val • y + b.val • y := by
  rw [ZMod.val_add]
  have hdiv : n * ((a.val + b.val) / n) + (a.val + b.val) % n = a.val + b.val :=
    Nat.div_add_mod (a.val + b.val) n
  have h0 : (n * ((a.val + b.val) / n)) • y = 0 := mul_nsmul_eq_zero hy _
  calc ((a.val + b.val) % n) • y
      = 0 + ((a.val + b.val) % n) • y := (zero_add _).symm
    _ = (n * ((a.val + b.val) / n)) • y + ((a.val + b.val) % n) • y := by rw [h0]
    _ = (n * ((a.val + b.val) / n) + (a.val + b.val) % n) • y := (add_nsmul _ _ _).symm
    _ = (a.val + b.val) • y := by rw [hdiv]
    _ = a.val • y + b.val • y := add_nsmul _ _ _

private lemma zmod_val_one_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    (1 : ZMod n).val = 1 := by
  haveI : NeZero n := ⟨by omega⟩
  rw [← Nat.cast_one, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]

private lemma nsmul_zmod_val_one {G : Type*} [AddCommGroup G] {n : ℕ} (hn : 0 < n)
    {y : G} (hy : n • y = 0) :
    (1 : ZMod n).val • y = y := by
  by_cases h1 : n = 1
  · subst h1
    have hy0 : y = 0 := by simpa using hy
    simp [hy0]
  · rw [zmod_val_one_of_two_le (by omega), one_nsmul]

private lemma zmod_val_nsmul_one {n : ℕ} [NeZero n] (x : ZMod n) :
    x.val • (1 : ZMod n) = x := by
  rw [nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]

private lemma exists_fin_prod_zmod (G : Type) [AddCommGroup G] [Finite G] :
    ∃ (r : ℕ) (d : Fin r → ℕ), (∀ i, 2 ≤ d i) ∧
      Nonempty (G ≃+ ((i : Fin r) → ZMod (d i))) := by
  classical
  haveI : Fintype G := Fintype.ofFinite G
  obtain ⟨ι, hι, n, hn, ⟨e⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite' G
  let φ : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let d : Fin (Fintype.card ι) → ℕ := fun j => n (φ.symm j)
  refine ⟨Fintype.card ι, d, fun j => ?_, ?_⟩
  · have h := hn (φ.symm j)
    show 2 ≤ d j
    dsimp only [d]
    omega
  · refine ⟨e.trans ((DirectSum.addEquivProd (fun i => ZMod (n i))).trans ?_)⟩
    exact { toEquiv := Equiv.piCongrLeft' (fun i => ZMod (n i)) φ, map_add' := fun _ _ => rfl }

private lemma exists_perm_antitone :
    ∀ (r : ℕ) (f : Fin r → ℕ), ∃ σ : Equiv.Perm (Fin r), Antitone (f ∘ σ) := by
  intro r
  induction r with
  | zero =>
    intro f
    exact ⟨Equiv.refl _, fun i => Fin.elim0 i⟩
  | succ r ih =>
    intro f
    obtain ⟨m, _, hm⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
    let τ : Equiv.Perm (Fin (r + 1)) := Equiv.swap 0 m
    have hτ0 : ∀ j : Fin (r + 1), (f ∘ τ) j ≤ (f ∘ τ) 0 := by
      intro j
      simp only [Function.comp_apply, τ, Equiv.swap_apply_left]
      exact hm (τ j) (Finset.mem_univ _)
    obtain ⟨σ', hσ'⟩ := ih (fun i : Fin r => (f ∘ τ) i.succ)
    let extFun (π : Equiv.Perm (Fin r)) : Fin (r + 1) → Fin (r + 1) :=
      Fin.cases 0 (fun i => (π i).succ)
    let σ_ext : Equiv.Perm (Fin (r + 1)) :=
      { toFun := extFun σ'
        invFun := extFun σ'.symm
        left_inv := fun i => Fin.cases (by simp [extFun]) (fun j => by simp [extFun]) i
        right_inv := fun i => Fin.cases (by simp [extFun]) (fun j => by simp [extFun]) i }
    refine ⟨σ_ext.trans τ, ?_⟩
    intro a b
    refine Fin.cases (fun _ => hτ0 (σ_ext b)) (fun i => ?_) a
    refine Fin.cases (fun hab => absurd (Fin.val_le_of_le hab) (by simp only [Fin.val_succ, Fin.val_zero]; omega)) (fun j hab => ?_) b
    have hij : i ≤ j := Fin.succ_le_succ_iff.mp hab
    change (f ∘ τ) (σ' j).succ ≤ (f ∘ τ) (σ' i).succ
    exact hσ' hij

private lemma card_zmod_ker_eq_gcd (n m : ℕ) (hn : 0 < n) (hm : 0 < m) :
    Nat.card (kerNsmul (ZMod n) m) = Nat.gcd n m := by
  haveI : NeZero n := ⟨by omega⟩
  let g := Nat.gcd n m
  let q := n / g
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left m hn
  have hqg : q * g = n := Nat.div_mul_cancel (Nat.gcd_dvd_left n m)
  have hq_pos : 0 < q := Nat.pos_of_ne_zero fun hq0 => by
    rw [hq0, zero_mul] at hqg
    omega
  have hq_dvd_val : ∀ x : kerNsmul (ZMod n) m, q ∣ x.1.val := by
    intro x
    have hx : m • x.1 = 0 := x.2
    have hcast : ((m * x.1.val : ℕ) : ZMod n) = 0 := by
      rw [Nat.cast_mul, ZMod.natCast_zmod_val, ← nsmul_eq_mul]
      exact hx
    have hndvd : n ∣ m * x.1.val := (ZMod.natCast_eq_zero_iff (m * x.1.val) n).mp hcast
    have hmg : m = g * (m / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right n m)).symm
    have h1 : g * q ∣ g * ((m / g) * x.1.val) := by
      have hn' : g * q = n := by rw [mul_comm]; exact hqg
      rw [hn', ← mul_assoc, ← hmg]
      exact hndvd
    have h2 : q ∣ (m / g) * x.1.val := (Nat.mul_dvd_mul_iff_left hg_pos).mp h1
    have hcop : Nat.Coprime q (m / g) := Nat.coprime_div_gcd_div_gcd hg_pos
    exact hcop.dvd_of_dvd_mul_left h2
  let e : Fin g ≃ kerNsmul (ZMod n) m :=
    { toFun := fun j =>
        ⟨((j.val * q : ℕ) : ZMod n), by
          rw [mem_kerNsmul, nsmul_eq_mul, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
          have hmg : m = g * (m / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right n m)).symm
          refine ⟨j.val * (m / g), ?_⟩
          calc m * (j.val * q)
              = (g * (m / g)) * (j.val * q) := by rw [← hmg]
            _ = (q * g) * (j.val * (m / g)) := by ring
            _ = n * (j.val * (m / g)) := by rw [hqg]⟩
      invFun := fun x =>
        ⟨x.1.val / q, by
          have hlt : x.1.val < q * g := by rw [hqg]; exact x.1.val_lt
          exact (Nat.div_lt_iff_lt_mul hq_pos).mpr (by rw [mul_comm]; exact hlt)⟩
      left_inv := fun j => by
        apply Fin.ext
        have hlt : j.val * q < n := by
          rw [← hqg, mul_comm q g]
          exact Nat.mul_lt_mul_of_pos_right j.isLt hq_pos
        change (((j.val * q : ℕ) : ZMod n).val) / q = j.val
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.mul_div_cancel _ hq_pos]
      right_inv := fun x => by
        apply Subtype.ext
        change (((x.1.val / q) * q : ℕ) : ZMod n) = x.1
        rw [Nat.div_mul_cancel (hq_dvd_val x), ZMod.natCast_zmod_val] }
  rw [← Nat.card_congr e, Nat.card_fin]

private lemma card_zmod_hom_eq_gcd (n m : ℕ) (hn : 0 < n) (hm : 0 < m) :
    Nat.card (ZMod n →+ ZMod m) = Nat.gcd n m := by
  haveI : NeZero n := ⟨by omega⟩
  haveI : NeZero m := ⟨by omega⟩
  let e : (ZMod n →+ ZMod m) ≃ kerNsmul (ZMod m) n :=
    { toFun := fun f =>
        ⟨f 1, by
          rw [mem_kerNsmul, ← map_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_self, map_zero]⟩
      invFun := fun y =>
        { toFun := fun z => z.val • y.1
          map_zero' := by simp
          map_add' := fun a b => nsmul_zmod_val_add y.2 a b }
      left_inv := fun f => by
        ext z
        change z.val • f 1 = f z
        rw [← map_nsmul, zmod_val_nsmul_one]
      right_inv := fun y => by
        apply Subtype.ext
        exact nsmul_zmod_val_one hn y.2 }
  rw [Nat.card_congr e, card_zmod_ker_eq_gcd m n hm hn, Nat.gcd_comm]

private lemma card_hom_zmod_eq_card_ker (A : Type) [AddCommGroup A] [Finite A]
    (m : ℕ) (hm : 0 < m) :
    Nat.card (A →+ ZMod m) = Nat.card (kerNsmul A m) := by
  classical
  obtain ⟨r, d, hd, ⟨eA⟩⟩ := exists_fin_prod_zmod A
  have hd_pos : ∀ i, 0 < d i := fun i => by have := hd i; omega
  let P := (i : Fin r) → ZMod (d i)
  let eKer1 : kerNsmul A m ≃ kerNsmul P m :=
    { toFun := fun x => ⟨eA x.1, by rw [mem_kerNsmul, ← map_nsmul, mem_kerNsmul.mp x.2, map_zero]⟩
      invFun := fun y => ⟨eA.symm y.1, by rw [mem_kerNsmul, ← map_nsmul, mem_kerNsmul.mp y.2, map_zero]⟩
      left_inv := fun x => Subtype.ext (eA.symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (eA.apply_symm_apply y.1) }
  let eKer2 : kerNsmul P m ≃ ((i : Fin r) → kerNsmul (ZMod (d i)) m) :=
    { toFun := fun y i => ⟨y.1 i, by
        rw [mem_kerNsmul]
        have hy : (m • (y.1 : (i : Fin r) → ZMod (d i))) i =
            (0 : (i : Fin r) → ZMod (d i)) i :=
          congrFun (mem_kerNsmul.mp y.2) i
        rw [Pi.smul_apply, Pi.zero_apply] at hy
        exact hy⟩
      invFun := fun z => ⟨fun i => (z i).1, by
        rw [mem_kerNsmul]
        change (m • (fun i => (z i).1) : (i : Fin r) → ZMod (d i)) = 0
        ext i
        rw [Pi.smul_apply, Pi.zero_apply]
        exact mem_kerNsmul.mp (z i).2⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => by ext i; rfl }
  let eHom1 : (A →+ ZMod m) ≃ (P →+ ZMod m) :=
    { toFun := fun f => f.comp eA.symm.toAddMonoidHom
      invFun := fun g => g.comp eA.toAddMonoidHom
      left_inv := fun f => by ext x; simp
      right_inv := fun g => by ext y; simp }
  let eHom2 : (P →+ ZMod m) ≃ ((i : Fin r) → (ZMod (d i) →+ ZMod m)) :=
    { toFun := fun f i => f.comp (AddMonoidHom.single (fun l => ZMod (d l)) i)
      invFun := fun g =>
        { toFun := fun x => ∑ i : Fin r, g i (x i)
          map_zero' := by
            change ∑ i : Fin r, g i 0 = 0
            simp only [map_zero, Finset.sum_const_zero]
          map_add' := fun x y => by
            change ∑ i : Fin r, g i (x i + y i) = (∑ i : Fin r, g i (x i)) + ∑ i : Fin r, g i (y i)
            simp only [map_add, Finset.sum_add_distrib] }
      left_inv := fun f => by
        apply AddMonoidHom.ext
        intro x
        simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, AddMonoidHom.comp_apply, AddMonoidHom.single_apply]
        rw [← map_sum]
        congr 1
        change (∑ i : Fin r, (Pi.single (M := fun l => ZMod (d l)) i (x i))) =
          (x : (l : Fin r) → ZMod (d l))
        ext j
        rw [Finset.sum_apply, Finset.sum_eq_single j]
        · exact Pi.single_eq_same (M := fun l => ZMod (d l)) j (x j)
        · intro i _ hij
          exact Pi.single_eq_of_ne (M := fun l => ZMod (d l)) (Ne.symm hij) (x i)
        · intro hj; exact absurd (Finset.mem_univ j) hj
      right_inv := fun g => by
        ext i a
        simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, AddMonoidHom.comp_apply]
        rw [Finset.sum_eq_single i]
        · change (g i) (Pi.single (M := fun l => ZMod (d l)) i a i) = (g i) a
          rw [Pi.single_eq_same (M := fun l => ZMod (d l))]
        · intro j _ hji
          change (g j) (Pi.single (M := fun l => ZMod (d l)) i a j) = 0
          rw [Pi.single_eq_of_ne (M := fun l => ZMod (d l)) hji, map_zero]
        · intro hi; exact absurd (Finset.mem_univ i) hi }
  haveI : ∀ i, NeZero (d i) := fun i => ⟨(hd_pos i).ne'⟩
  haveI : NeZero m := ⟨hm.ne'⟩
  haveI : ∀ i : Fin r, Finite (ZMod (d i) →+ ZMod m) := fun i =>
    Finite.of_injective (fun f : ZMod (d i) →+ ZMod m => (f : ZMod (d i) → ZMod m)) DFunLike.coe_injective
  have hcard_ker : Nat.card (kerNsmul A m) = ∏ i : Fin r, Nat.gcd (d i) m := by
    rw [Nat.card_congr (eKer1.trans eKer2), nat_card_pi_fin]
    refine Finset.prod_congr rfl fun i _ => card_zmod_ker_eq_gcd (d i) m (hd_pos i) hm
  have hcard_hom : Nat.card (A →+ ZMod m) = ∏ i : Fin r, Nat.gcd (d i) m := by
    rw [Nat.card_congr (eHom1.trans eHom2), nat_card_pi_fin]
    refine Finset.prod_congr rfl fun i _ => card_zmod_hom_eq_gcd (d i) m (hd_pos i) hm
  rw [hcard_hom, hcard_ker]

private def embedZMod (p : ℕ) [Fact p.Prime] {a N : ℕ} (haN : a ≤ N) :
    ZMod (p ^ a) →+ ZMod (p ^ N) where
  toFun x := ((x.val * p ^ (N - a) : ℕ) : ZMod (p ^ N))
  map_zero' := by simp
  map_add' x y := by
    have hp : 0 < p := (Fact.out : p.Prime).pos
    have hpa : 0 < p ^ a := pow_pos hp a
    haveI : NeZero (p ^ a) := ⟨by omega⟩
    have hpow : p ^ a * p ^ (N - a) = p ^ N := by rw [← pow_add, Nat.add_sub_of_le haN]
    rw [ZMod.val_add]
    have hdiv : p ^ a * ((x.val + y.val) / p ^ a) + (x.val + y.val) % p ^ a = x.val + y.val :=
      Nat.div_add_mod (x.val + y.val) (p ^ a)
    have hmul :
        p ^ N * ((x.val + y.val) / p ^ a) + ((x.val + y.val) % p ^ a) * p ^ (N - a) =
          x.val * p ^ (N - a) + y.val * p ^ (N - a) := by
      calc p ^ N * ((x.val + y.val) / p ^ a) + ((x.val + y.val) % p ^ a) * p ^ (N - a)
          = (p ^ a * p ^ (N - a)) * ((x.val + y.val) / p ^ a) +
              ((x.val + y.val) % p ^ a) * p ^ (N - a) := by rw [hpow]
        _ = (p ^ a * ((x.val + y.val) / p ^ a) + (x.val + y.val) % p ^ a) * p ^ (N - a) := by ring
        _ = (x.val + y.val) * p ^ (N - a) := by rw [hdiv]
        _ = x.val * p ^ (N - a) + y.val * p ^ (N - a) := by ring
    have hcast := congrArg (fun t : ℕ => (t : ZMod (p ^ N))) hmul
    simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add] at hcast
    simp only [Nat.cast_mul]
    exact hcast

private lemma embedZMod_injective (p : ℕ) [Fact p.Prime] {a N : ℕ} (haN : a ≤ N) :
    Function.Injective (embedZMod p haN) := by
  intro x y hxy
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hpa : 0 < p ^ a := pow_pos hp a
  have hpNa : 0 < p ^ (N - a) := pow_pos hp (N - a)
  haveI : NeZero (p ^ a) := ⟨by omega⟩
  haveI : NeZero (p ^ N) := ⟨(pow_pos hp N).ne'⟩
  have hpow : p ^ a * p ^ (N - a) = p ^ N := by rw [← pow_add, Nat.add_sub_of_le haN]
  have hx_lt : x.val * p ^ (N - a) < p ^ N := by
    rw [← hpow]
    exact Nat.mul_lt_mul_of_pos_right x.val_lt hpNa
  have hy_lt : y.val * p ^ (N - a) < p ^ N := by
    rw [← hpow]
    exact Nat.mul_lt_mul_of_pos_right y.val_lt hpNa
  have hval := congrArg ZMod.val hxy
  change ((x.val * p ^ (N - a) : ℕ) : ZMod (p ^ N)).val =
    ((y.val * p ^ (N - a) : ℕ) : ZMod (p ^ N)).val at hval
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hx_lt, ZMod.val_natCast, Nat.mod_eq_of_lt hy_lt] at hval
  exact ZMod.val_injective (p ^ a) (Nat.eq_of_mul_eq_mul_right hpNa hval)

private lemma embedZMod_killed (p : ℕ) [Fact p.Prime] {a N : ℕ} (haN : a ≤ N) (x : ZMod (p ^ a)) :
    (p ^ a) • embedZMod p haN x = 0 := by
  have hpow : p ^ a * p ^ (N - a) = p ^ N := by rw [← pow_add, Nat.add_sub_of_le haN]
  change (p ^ a) • ((x.val * p ^ (N - a) : ℕ) : ZMod (p ^ N)) = 0
  rw [nsmul_eq_mul, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
  refine ⟨x.val, ?_⟩
  calc p ^ a * (x.val * p ^ (N - a))
      = (p ^ a * p ^ (N - a)) * x.val := by ring
    _ = p ^ N * x.val := by rw [hpow]

private lemma embedZMod_surj_ker (p : ℕ) [Fact p.Prime] {a N : ℕ} (haN : a ≤ N)
    (y : ZMod (p ^ N)) (hy : (p ^ a) • y = 0) :
    ∃ x : ZMod (p ^ a), embedZMod p haN x = y := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hpa : 0 < p ^ a := pow_pos hp a
  have hpNa : 0 < p ^ (N - a) := pow_pos hp (N - a)
  haveI : NeZero (p ^ a) := ⟨by omega⟩
  haveI : NeZero (p ^ N) := ⟨(pow_pos hp N).ne'⟩
  have hpow : p ^ a * p ^ (N - a) = p ^ N := by rw [← pow_add, Nat.add_sub_of_le haN]
  have hcast : ((p ^ a * y.val : ℕ) : ZMod (p ^ N)) = 0 := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, ← nsmul_eq_mul]
    exact hy
  have hdvd : p ^ a * p ^ (N - a) ∣ p ^ a * y.val := by
    rw [hpow]
    exact (ZMod.natCast_eq_zero_iff _ _).mp hcast
  have hdvd' : p ^ (N - a) ∣ y.val := (Nat.mul_dvd_mul_iff_left hpa).mp hdvd
  let q := y.val / p ^ (N - a)
  have hq_lt : q < p ^ a := by
    have hlt : y.val < p ^ a * p ^ (N - a) := by rw [hpow]; exact y.val_lt
    exact (Nat.div_lt_iff_lt_mul hpNa).mpr hlt
  refine ⟨(q : ZMod (p ^ a)), ?_⟩
  change (((q : ZMod (p ^ a)).val * p ^ (N - a) : ℕ) : ZMod (p ^ N)) = y
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hq_lt, Nat.div_mul_cancel hdvd', ZMod.natCast_zmod_val]

private lemma embedZMod_smul_comm (p : ℕ) [Fact p.Prime] {a N : ℕ} (haN : a ≤ N)
    (x y : ZMod (p ^ a)) :
    x.val • embedZMod p haN y = y.val • embedZMod p haN x := by
  change x.val • ((y.val * p ^ (N - a) : ℕ) : ZMod (p ^ N)) =
    y.val • ((x.val * p ^ (N - a) : ℕ) : ZMod (p ^ N))
  rw [nsmul_eq_mul, nsmul_eq_mul, ← Nat.cast_mul, ← Nat.cast_mul]
  congr 1
  ring

private lemma card_dual_ker_eq_card_ker (p : ℕ) [Fact p.Prime]
    (A : Type) [AddCommGroup A] [Finite A] {j N : ℕ} (hjN : j ≤ N) :
    Nat.card (kerNsmul (A →+ ZMod (p ^ N)) (p ^ j)) = Nat.card (kerNsmul A (p ^ j)) := by
  classical
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hpj : 0 < p ^ j := pow_pos hp j
  let emb := embedZMod p hjN
  have hemb_inj := embedZMod_injective p hjN
  have hlift : ∀ χ : kerNsmul (A →+ ZMod (p ^ N)) (p ^ j),
      ∀ a : A, ∃ x : ZMod (p ^ j), emb x = χ.1 a := by
    intro χ a
    have hkill : (p ^ j) • χ.1 a = 0 := by
      have := DFunLike.congr_fun χ.2 a
      simpa [mem_kerNsmul] using this
    exact embedZMod_surj_ker p hjN (χ.1 a) hkill
  let toFun : (A →+ ZMod (p ^ j)) → kerNsmul (A →+ ZMod (p ^ N)) (p ^ j) := fun f =>
    ⟨emb.comp f, by
      rw [mem_kerNsmul]
      ext a
      exact embedZMod_killed p hjN (f a)⟩
  let invFun : kerNsmul (A →+ ZMod (p ^ N)) (p ^ j) → (A →+ ZMod (p ^ j)) := fun χ =>
    { toFun := fun a => Classical.choose (hlift χ a)
      map_zero' := by
        apply hemb_inj
        rw [Classical.choose_spec (hlift χ 0), map_zero, map_zero]
      map_add' := fun a b => by
        apply hemb_inj
        have hab := Classical.choose_spec (hlift χ (a + b))
        have ha := Classical.choose_spec (hlift χ a)
        have hb := Classical.choose_spec (hlift χ b)
        calc emb (Classical.choose (hlift χ (a + b)))
            = χ.1 (a + b) := hab
          _ = χ.1 a + χ.1 b := map_add χ.1 a b
          _ = emb (Classical.choose (hlift χ a)) + emb (Classical.choose (hlift χ b)) := by
              rw [ha, hb]
          _ = emb (Classical.choose (hlift χ a) + Classical.choose (hlift χ b)) :=
              (map_add emb _ _).symm }
  let e : (A →+ ZMod (p ^ j)) ≃ kerNsmul (A →+ ZMod (p ^ N)) (p ^ j) :=
    { toFun := toFun
      invFun := invFun
      left_inv := fun f => by
        ext a
        apply hemb_inj
        exact Classical.choose_spec (hlift (toFun f) a)
      right_inv := fun χ => by
        apply Subtype.ext
        ext a
        exact Classical.choose_spec (hlift χ a) }
  rw [← Nat.card_congr e, card_hom_zmod_eq_card_ker A (p ^ j) hpj]

private lemma exists_nonzero_hom_zmod (p : ℕ) [Fact p.Prime] {N : ℕ}
    (Q : Type) [AddCommGroup Q] [Finite Q] [Nontrivial Q]
    (hkill : ∀ q : Q, (p ^ N) • q = 0) :
    ∃ ψ : Q →+ ZMod (p ^ N), ψ ≠ 0 := by
  classical
  have hp : p.Prime := Fact.out
  obtain ⟨r, d, hd, ⟨eQ⟩⟩ := exists_fin_prod_zmod Q
  have hr : 0 < r := by
    by_contra hr0
    have h0 : r = 0 := by omega
    subst h0
    obtain ⟨x, y, hxy⟩ := exists_pair_ne Q
    exact hxy (eQ.injective (funext fun i => Fin.elim0 i))
  let i0 : Fin r := ⟨0, hr⟩
  have hd0_ge : 2 ≤ d i0 := hd i0
  haveI : NeZero (d i0) := ⟨by omega⟩
  have hd0_dvd : d i0 ∣ p ^ N := by
    let x0 : Q := eQ.symm (Pi.single i0 (1 : ZMod (d i0)))
    have hx0 := hkill x0
    have h1 : (p ^ N) • eQ x0 = 0 := by rw [← map_nsmul, hx0, map_zero]
    have h2 := congrFun h1 i0
    simp only [x0, eQ.apply_symm_apply, Pi.smul_apply, Pi.single_eq_same,
      nsmul_eq_mul, mul_one, Pi.zero_apply] at h2
    exact (ZMod.natCast_eq_zero_iff (p ^ N) (d i0)).mp h2
  obtain ⟨a, haN, hd0_eq⟩ := (Nat.dvd_prime_pow hp).mp hd0_dvd
  have ha_pos : 1 ≤ a := by
    by_contra ha0
    have : a = 0 := by omega
    rw [this, pow_zero] at hd0_eq
    omega
  let castZ : ZMod (d i0) ≃+ ZMod (p ^ a) := zmodAddEquivOfEq hd0_eq
  let eval0 : ((i : Fin r) → ZMod (d i)) →+ ZMod (d i0) :=
    { toFun := fun x => x i0, map_zero' := rfl, map_add' := fun _ _ => rfl }
  let proj : Q →+ ZMod (d i0) := eval0.comp eQ.toAddMonoidHom
  let ψ : Q →+ ZMod (p ^ N) := (embedZMod p haN).comp (castZ.toAddMonoidHom.comp proj)
  refine ⟨ψ, ?_⟩
  intro hψ0
  let x0 : Q := eQ.symm (Pi.single i0 (1 : ZMod (d i0)))
  have hval : ψ x0 = 0 := by rw [hψ0]; rfl
  have hproj : proj x0 = (1 : ZMod (d i0)) := by
    change eQ (eQ.symm (Pi.single i0 (1 : ZMod (d i0)))) i0 = 1
    rw [eQ.apply_symm_apply, Pi.single_eq_same]
  have hcast_ne : castZ (1 : ZMod (d i0)) ≠ 0 := by
    intro h0
    have h10 : (1 : ZMod (d i0)) = 0 := castZ.injective (h0.trans (map_zero castZ).symm)
    have hv := congrArg ZMod.val h10
    rw [zmod_val_one_of_two_le hd0_ge, ZMod.val_zero] at hv
    omega
  have hzero : castZ (proj x0) = 0 :=
    embedZMod_injective p haN (by simpa [ψ] using hval)
  rw [hproj] at hzero
  exact hcast_ne hzero

private lemma surj_equiv_dual_inj (p : ℕ) [Fact p.Prime]
    (A : Type) [AddCommGroup A] [Finite A]
    (k : ℕ) (e : Fin k → ℕ) (N : ℕ) (heN : ∀ i, e i + 1 ≤ N) :
    Nonempty ({f : A →+ ((i : Fin k) → ZMod (p ^ (e i + 1))) // Function.Surjective f} ≃
      {g : ((i : Fin k) → ZMod (p ^ (e i + 1))) →+ (A →+ ZMod (p ^ N)) // Function.Injective g}) := by
  classical
  have hp : p.Prime := Fact.out
  have hp_ge2 : 2 ≤ p := hp.two_le
  have hpow_ge2 : ∀ i : Fin k, 2 ≤ p ^ (e i + 1) := fun i => by
    calc 2 ≤ p := hp_ge2
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ (e i + 1) := Nat.pow_le_pow_right hp.pos (by omega)
  haveI : ∀ i : Fin k, NeZero (p ^ (e i + 1)) := fun i => ⟨by have := hpow_ge2 i; omega⟩
  let B0 := (i : Fin k) → ZMod (p ^ (e i + 1))
  let D := A →+ ZMod (p ^ N)
  let u : Fin k → B0 := fun i => Pi.single i (1 : ZMod (p ^ (e i + 1)))
  have hsum_u : ∀ c : B0, ∑ i : Fin k, (c i).val • u i = c := by
    intro c
    change (∑ i : Fin k, (c i).val • (u i : (l : Fin k) → ZMod (p ^ (e l + 1))) :
      (l : Fin k) → ZMod (p ^ (e l + 1))) = (c : (l : Fin k) → ZMod (p ^ (e l + 1)))
    ext j
    rw [Finset.sum_apply]
    rw [Finset.sum_eq_single j]
    · rw [Pi.smul_apply]
      dsimp only [u]
      rw [Pi.single_eq_same, zmod_val_nsmul_one]
    · intro i _ hij
      rw [Pi.smul_apply]
      dsimp only [u]
      rw [Pi.single_eq_of_ne (Ne.symm hij), smul_zero]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have hu_kill : ∀ i : Fin k, (p ^ (e i + 1)) • u i = 0 := by
    intro i
    change ((p ^ (e i + 1)) • (u i : (l : Fin k) → ZMod (p ^ (e l + 1))) :
      (l : Fin k) → ZMod (p ^ (e l + 1))) = 0
    ext j
    rw [Pi.smul_apply, Pi.zero_apply]
    dsimp only [u]
    by_cases hij : j = i
    · subst hij
      rw [Pi.single_eq_same, nsmul_eq_mul, mul_one, ZMod.natCast_self]
    · rw [Pi.single_eq_of_ne hij, smul_zero]
  let Φ : (A →+ B0) → (B0 →+ D) := fun f =>
    { toFun := fun c =>
        { toFun := fun a => ∑ i : Fin k, (c i).val • embedZMod p (heN i) (f a i)
          map_zero' := by
            rw [map_zero]
            change ∑ i : Fin k, (c i).val • embedZMod p (heN i) 0 = 0
            simp only [map_zero, smul_zero, Finset.sum_const_zero]
          map_add' := fun a₁ a₂ => by
            rw [map_add]
            change ∑ i : Fin k, (c i).val • embedZMod p (heN i) (f a₁ i + f a₂ i) =
              (∑ i : Fin k, (c i).val • embedZMod p (heN i) (f a₁ i)) +
              (∑ i : Fin k, (c i).val • embedZMod p (heN i) (f a₂ i))
            simp only [map_add, smul_add, Finset.sum_add_distrib] }
      map_zero' := by
        ext a
        change ∑ i : Fin k, (0 : ZMod (p ^ (e i + 1))).val • embedZMod p (heN i) (f a i) = 0
        simp only [ZMod.val_zero, zero_smul, Finset.sum_const_zero]
      map_add' := fun c₁ c₂ => by
        ext a
        change ∑ i : Fin k, (c₁ i + c₂ i).val • embedZMod p (heN i) (f a i) =
          (∑ i : Fin k, (c₁ i).val • embedZMod p (heN i) (f a i)) +
          (∑ i : Fin k, (c₂ i).val • embedZMod p (heN i) (f a i))
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ =>
          nsmul_zmod_val_add (embedZMod_killed p (heN i) (f a i)) (c₁ i) (c₂ i) }
  have hlift_g : ∀ (g : B0 →+ D) (i : Fin k) (a : A),
      ∃ x : ZMod (p ^ (e i + 1)), embedZMod p (heN i) x = g (u i) a := by
    intro g i a
    have hkill : (p ^ (e i + 1)) • g (u i) a = 0 := by
      have h1 : (p ^ (e i + 1)) • (g (u i) : A →+ ZMod (p ^ N)) = 0 := by
        rw [← map_nsmul, hu_kill i, map_zero]
      have h2 := DFunLike.congr_fun h1 a
      rw [addMonoidHom_nsmul_apply, AddMonoidHom.zero_apply] at h2
      exact h2
    exact embedZMod_surj_ker p (heN i) (g (u i) a) hkill
  let Ψ : (B0 →+ D) → (A →+ B0) := fun g =>
    { toFun := fun a i => Classical.choose (hlift_g g i a)
      map_zero' := by
        ext i
        apply embedZMod_injective p (heN i)
        rw [Classical.choose_spec (hlift_g g i 0), map_zero, Pi.zero_apply, map_zero]
      map_add' := fun a₁ a₂ => by
        ext i
        apply embedZMod_injective p (heN i)
        change embedZMod p (heN i) (Classical.choose (hlift_g g i (a₁ + a₂))) =
          embedZMod p (heN i) (Classical.choose (hlift_g g i a₁) + Classical.choose (hlift_g g i a₂))
        have h12 := Classical.choose_spec (hlift_g g i (a₁ + a₂))
        have h1 := Classical.choose_spec (hlift_g g i a₁)
        have h2 := Classical.choose_spec (hlift_g g i a₂)
        calc embedZMod p (heN i) (Classical.choose (hlift_g g i (a₁ + a₂)))
            = g (u i) (a₁ + a₂) := h12
          _ = g (u i) a₁ + g (u i) a₂ := map_add (g (u i)) a₁ a₂
          _ = embedZMod p (heN i) (Classical.choose (hlift_g g i a₁)) +
              embedZMod p (heN i) (Classical.choose (hlift_g g i a₂)) := by rw [h1, h2]
          _ = embedZMod p (heN i)
              (Classical.choose (hlift_g g i a₁) + Classical.choose (hlift_g g i a₂)) :=
              (map_add (embedZMod p (heN i)) _ _).symm }
  have hΦ_u : ∀ (f : A →+ B0) (i : Fin k) (a : A), Φ f (u i) a = embedZMod p (heN i) (f a i) := by
    intro f i a
    change ∑ j : Fin k, (u i j).val • embedZMod p (heN j) (f a j) = embedZMod p (heN i) (f a i)
    rw [Finset.sum_eq_single i]
    · simp only [u, Pi.single_eq_same, zmod_val_one_of_two_le (hpow_ge2 i), one_nsmul]
    · intro j _ hji
      simp [u, Pi.single_eq_of_ne hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hleft : ∀ f : A →+ B0, Ψ (Φ f) = f := by
    intro f
    ext a i
    apply embedZMod_injective p (heN i)
    change embedZMod p (heN i) (Classical.choose (hlift_g (Φ f) i a)) = embedZMod p (heN i) (f a i)
    rw [Classical.choose_spec (hlift_g (Φ f) i a), hΦ_u]
  have hright : ∀ g : B0 →+ D, Φ (Ψ g) = g := by
    intro g
    apply AddMonoidHom.ext
    intro c
    apply AddMonoidHom.ext
    intro a
    change ∑ i : Fin k, (c i).val • embedZMod p (heN i) (Classical.choose (hlift_g g i a)) = g c a
    have h1 : ∀ i : Fin k,
        (c i).val • embedZMod p (heN i) (Classical.choose (hlift_g g i a)) =
          (c i).val • g (u i) a := by
      intro i
      rw [Classical.choose_spec (hlift_g g i a)]
    rw [Finset.sum_congr rfl fun i _ => h1 i]
    have h2 : (g c : A →+ ZMod (p ^ N)) =
        ∑ i : Fin k, (c i).val • (g (u i) : A →+ ZMod (p ^ N)) := by
      conv_lhs => rw [← hsum_u c]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => map_nsmul g (c i).val (u i)
    rw [h2, addMonoidHom_sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact (addMonoidHom_nsmul_apply (c i).val (g (u i)) a).symm
  have hsurj_iff : ∀ f : A →+ B0, Function.Surjective f ↔ Function.Injective (Φ f) := by
    intro f
    constructor
    · intro hsurj c₁ c₂ heq
      have hsub : Φ f (c₁ - c₂) = 0 := by rw [map_sub, heq, sub_self]
      suffices h0 : c₁ - c₂ = 0 from sub_eq_zero.mp h0
      ext i
      obtain ⟨a, ha⟩ := hsurj (u i)
      have h0 : Φ f (c₁ - c₂) a = 0 := by rw [hsub]; rfl
      change ∑ j : Fin k, ((c₁ - c₂) j).val • embedZMod p (heN j) (f a j) = 0 at h0
      rw [ha, Finset.sum_eq_single i] at h0
      · simp only [u, Pi.single_eq_same] at h0
        rw [embedZMod_smul_comm p (heN i), zmod_val_one_of_two_le (hpow_ge2 i), one_nsmul] at h0
        exact embedZMod_injective p (heN i) (h0.trans (map_zero _).symm)
      · intro j _ hji
        simp [u, Pi.single_eq_of_ne hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    · intro hinj
      by_contra hnsurj
      let Q := B0 ⧸ f.range
      have hQ_nontriv : Nontrivial Q := by
        have hex : ∃ b : B0, b ∉ f.range := by
          by_contra hall
          push Not at hall
          exact hnsurj fun b => hall b
        obtain ⟨b, hb⟩ := hex
        refine ⟨⟨QuotientAddGroup.mk b, 0, ?_⟩⟩
        intro h0
        exact hb ((QuotientAddGroup.eq_zero_iff b).mp h0)
      have hQ_kill : ∀ q : Q, (p ^ N) • q = 0 := by
        intro q
        obtain ⟨b, rfl⟩ := QuotientAddGroup.mk'_surjective f.range q
        rw [← map_nsmul]
        have hb0 : (p ^ N) • b = 0 := by
          change ((p ^ N) • (b : (l : Fin k) → ZMod (p ^ (e l + 1))) :
            (l : Fin k) → ZMod (p ^ (e l + 1))) = 0
          ext i
          rw [Pi.smul_apply, Pi.zero_apply, nsmul_eq_mul]
          have hdvd : p ^ (e i + 1) ∣ p ^ N := Nat.pow_dvd_pow p (heN i)
          rw [(ZMod.natCast_eq_zero_iff (p ^ N) (p ^ (e i + 1))).mpr hdvd, zero_mul]
        rw [hb0, map_zero]
      obtain ⟨ψ, hψne⟩ := exists_nonzero_hom_zmod p Q hQ_kill
      let η : B0 →+ ZMod (p ^ N) := ψ.comp (QuotientAddGroup.mk' f.range)
      have hηne : η ≠ 0 := by
        intro h0
        apply hψne
        apply AddMonoidHom.ext
        intro q
        obtain ⟨b, rfl⟩ := QuotientAddGroup.mk'_surjective f.range q
        exact DFunLike.congr_fun h0 b
      have hηf : ∀ a : A, η (f a) = 0 := by
        intro a
        change ψ (QuotientAddGroup.mk (f a)) = 0
        have hmem : f a ∈ f.range := ⟨a, rfl⟩
        rw [(QuotientAddGroup.eq_zero_iff (f a)).mpr hmem, map_zero]
      have hlift_η : ∀ i : Fin k, ∃ x : ZMod (p ^ (e i + 1)), embedZMod p (heN i) x = η (u i) := by
        intro i
        apply embedZMod_surj_ker p (heN i)
        rw [← map_nsmul, hu_kill i, map_zero]
      let c : B0 := fun i => Classical.choose (hlift_η i)
      have hη_eq : ∀ b : B0, η b = ∑ i : Fin k, (c i).val • embedZMod p (heN i) (b i) := by
        intro b
        conv_lhs => rw [← hsum_u b]
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_nsmul, ← Classical.choose_spec (hlift_η i), embedZMod_smul_comm]
      have hcne : c ≠ 0 := by
        intro hc0
        apply hηne
        apply AddMonoidHom.ext
        intro b
        rw [hη_eq b, hc0]
        change ∑ i : Fin k, (0 : ZMod (p ^ (e i + 1))).val • embedZMod p (heN i) (b i) = 0
        simp only [ZMod.val_zero, zero_smul, Finset.sum_const_zero]
      have hΦc0 : Φ f c = 0 := by
        ext a
        change ∑ i : Fin k, (c i).val • embedZMod p (heN i) (f a i) = 0
        rw [← hη_eq (f a), hηf a]
      exact hcne (hinj (hΦc0.trans (map_zero (Φ f)).symm))
  exact ⟨{
    toFun := fun f => ⟨Φ f.1, (hsurj_iff f.1).mp f.2⟩
    invFun := fun g => ⟨Ψ g.1, (hsurj_iff (Ψ g.1)).mpr (by rw [hright g.1]; exact g.2)⟩
    left_inv := fun f => Subtype.ext (hleft f.1)
    right_inv := fun g => Subtype.ext (hright g.1) }⟩

private lemma smul_mem_of_not_dvd {G : Type*} [AddCommGroup G] (p : ℕ) [Fact p.Prime]
    (H : AddSubgroup G) (z : G) (hz : p • z = 0) {c : ℕ} (hndvd : ¬ p ∣ c) (hcz : c • z ∈ H) :
    z ∈ H := by
  have hc0 : (c : ZMod p) ≠ 0 := by
    intro h0
    exact hndvd ((ZMod.natCast_eq_zero_iff c p).mp h0)
  let v : ℕ := ((c : ZMod p)⁻¹).val
  have hcv : ((c * v : ℕ) : ZMod p) = 1 := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, mul_inv_cancel₀ hc0]
  have hmod : (c * v) % p = 1 := by
    have hval := congrArg ZMod.val hcv
    rw [ZMod.val_natCast, zmod_val_one_of_two_le (Fact.out : p.Prime).two_le] at hval
    exact hval
  have hdiv : p * (c * v / p) + 1 = c * v := by
    have := Nat.div_add_mod (c * v) p
    omega
  have hzeq : v • (c • z) = z := by
    calc v • (c • z)
        = (v * c) • z := (mul_nsmul_assoc v c z).symm
      _ = (c * v) • z := by rw [mul_comm]
      _ = (p * (c * v / p) + 1) • z := by rw [hdiv]
      _ = (p * (c * v / p)) • z + 1 • z := add_nsmul _ _ _
      _ = 0 + z := by rw [mul_nsmul_eq_zero hz, one_nsmul]
      _ = z := zero_add z
  rw [← hzeq]
  exact H.nsmul_mem hcz v

private lemma pow_smul_mem_of_lt {G : Type*} [AddCommGroup G] (p : ℕ) [Fact p.Prime]
    (H : AddSubgroup G) :
    ∀ (m : ℕ) (c : ℕ), 0 < c → c < p ^ (m + 1) →
      ∀ (y : G), (p ^ (m + 1)) • y = 0 → c • y ∈ H → (p ^ m) • y ∈ H := by
  have hp : p.Prime := Fact.out
  intro m
  induction m with
  | zero =>
    intro c hc0 hclt y hy hcy
    rw [pow_one] at hclt hy
    rw [pow_zero, one_nsmul]
    have hndvd : ¬ p ∣ c := Nat.not_dvd_of_pos_of_lt hc0 hclt
    exact smul_mem_of_not_dvd p H y hy hndvd hcy
  | succ m ih =>
    intro c hc0 hclt y hy hcy
    by_cases hdvd : p ∣ c
    · obtain ⟨c', rfl⟩ := hdvd
      have hc'0 : 0 < c' := by
        by_contra h0
        have : c' = 0 := by omega
        subst this
        omega
      have hc'lt : c' < p ^ (m + 1) := by
        have h1 : p * c' < p * p ^ (m + 1) := by
          simpa only [pow_succ'] using hclt
        exact Nat.lt_of_mul_lt_mul_left h1
      have hy' : (p ^ (m + 1)) • (p • y) = 0 := by
        rw [← mul_nsmul_assoc, ← pow_succ]
        exact hy
      have hcy' : c' • (p • y) ∈ H := by
        rw [← mul_nsmul_assoc, mul_comm]
        exact hcy
      have hres := ih c' hc'0 hc'lt (p • y) hy' hcy'
      rw [← mul_nsmul_assoc, ← pow_succ] at hres
      exact hres
    · let z : G := (p ^ (m + 1)) • y
      have hz : p • z = 0 := by
        dsimp only [z]
        rw [← mul_nsmul_assoc, ← pow_succ']
        exact hy
      have hcz : c • z ∈ H := by
        dsimp only [z]
        rw [← mul_nsmul_assoc, mul_comm, mul_nsmul_assoc]
        exact H.nsmul_mem hcy (p ^ (m + 1))
      exact smul_mem_of_not_dvd p H z hz hdvd hcz

private lemma card_domain_eq_card_codomain_mul_ker {X Y : Type*}
    [AddCommGroup X] [AddCommGroup Y] [Finite X] [Finite Y]
    (ψ : X →+ Y) (hsurj : Function.Surjective ψ) :
    Nat.card X = Nat.card Y * Nat.card ψ.ker := by
  classical
  choose s hs using hsurj
  let e : X ≃ Y × ψ.ker :=
    { toFun := fun x => (ψ x, ⟨x - s (ψ x), by simp [hs]⟩)
      invFun := fun q => s q.1 + q.2.1
      left_inv := fun x => by simp
      right_inv := fun q => by
        have h1 : ψ (s q.1 + q.2.1) = q.1 := by
          rw [map_add, hs, q.2.2, add_zero]
        apply Prod.ext
        · exact h1
        · apply Subtype.ext
          change s q.1 + q.2.1 - s (ψ (s q.1 + q.2.1)) = q.2.1
          rw [h1, add_sub_cancel_left] }
  rw [Nat.card_congr e, Nat.card_prod]

private lemma card_inj_pi_zmod (p : ℕ) [Fact p.Prime]
    (G : Type*) [AddCommGroup G] [Finite G] :
    ∀ (k : ℕ) (e : Fin k → ℕ), Antitone e →
      Nat.card {g : ((i : Fin k) → ZMod (p ^ (e i + 1))) →+ G // Function.Injective g} =
        ∏ i : Fin k, (Nat.card (kerNsmul G (p ^ (e i + 1))) -
          p ^ (i : ℕ) * Nat.card (kerNsmul G (p ^ (e i)))) := by
  classical
  have hp : p.Prime := Fact.out
  have hp_ge2 : 2 ≤ p := hp.two_le
  intro k
  induction k with
  | zero =>
    intro e _
    haveI : Unique {g : ((i : Fin 0) → ZMod (p ^ (e i + 1))) →+ G // Function.Injective g} :=
      { default := ⟨0, fun x y _ => funext fun i => Fin.elim0 i⟩
        uniq := fun g => Subtype.ext (by ext x; exact (congrArg g.1 (funext fun i => Fin.elim0 i)).trans (map_zero g.1)) }
    rw [Nat.card_unique, Finset.univ_eq_empty, Finset.prod_empty]
  | succ k ih =>
    intro e he
    let e' : Fin k → ℕ := fun i => e i.castSucc
    have he' : Antitone e' := fun a b hab => he (Fin.castSucc_le_castSucc_iff.mpr hab)
    let m : ℕ := e (Fin.last k)
    have hm_le : ∀ i : Fin k, m ≤ e' i := fun i => he (Fin.le_last i.castSucc)
    have hpow_ge2 : ∀ i : Fin (k + 1), 2 ≤ p ^ (e i + 1) := fun i => by
      calc 2 ≤ p := hp_ge2
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ (e i + 1) := Nat.pow_le_pow_right hp.pos (by omega)
    have hm_pow_ge2 : 2 ≤ p ^ (m + 1) := hpow_ge2 (Fin.last k)
    haveI : ∀ i : Fin (k + 1), NeZero (p ^ (e i + 1)) := fun i => ⟨by have := hpow_ge2 i; omega⟩
    haveI : NeZero (p ^ (m + 1)) := ⟨by omega⟩
    let B := (i : Fin (k + 1)) → ZMod (p ^ (e i + 1))
    let B' := (i : Fin k) → ZMod (p ^ (e' i + 1))
    let extB : B' → ZMod (p ^ (m + 1)) → B := fun b' z =>
      Fin.lastCases (motive := fun i => ZMod (p ^ (e i + 1))) z b'
    have hextB_last : ∀ b' z, extB b' z (Fin.last k) = z := fun b' z => by
      simp only [extB, Fin.lastCases_last]
    have hextB_cast : ∀ b' z (i : Fin k), extB b' z i.castSucc = b' i := fun b' z i => by
      simp only [extB, Fin.lastCases_castSucc]
    have hextB_add : ∀ b₁' b₂' z₁ z₂, extB (b₁' + b₂') (z₁ + z₂) = extB b₁' z₁ + extB b₂' z₂ := by
      intro b₁' b₂' z₁ z₂
      change (extB (b₁' + b₂') (z₁ + z₂) : (l : Fin (k + 1)) → ZMod (p ^ (e l + 1))) =
        (extB b₁' z₁ : (l : Fin (k + 1)) → ZMod (p ^ (e l + 1))) +
        (extB b₂' z₂ : (l : Fin (k + 1)) → ZMod (p ^ (e l + 1)))
      ext i
      rw [Pi.add_apply]
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [hextB_last, hextB_last, hextB_last]
      · rw [hextB_cast, hextB_cast, hextB_cast]
        rfl
    have hextB_zero : extB 0 0 = 0 := by
      change (extB 0 0 : (l : Fin (k + 1)) → ZMod (p ^ (e l + 1))) = 0
      ext i
      rw [Pi.zero_apply]
      refine Fin.lastCases ?_ (fun j => ?_) i
      · exact hextB_last 0 0
      · rw [hextB_cast]
        rfl
    let inLeft : B' →+ B :=
      { toFun := fun b' => extB b' 0
        map_zero' := hextB_zero
        map_add' := fun b₁' b₂' => by simpa using hextB_add b₁' b₂' 0 0 }
    have hinLeft_inj : Function.Injective inLeft := by
      intro b₁' b₂' h
      ext i
      have hi := congrFun h i.castSucc
      simpa [inLeft, hextB_cast] using hi
    let S := kerNsmul G (p ^ (m + 1))
    let injB' := {g' : B' →+ G // Function.Injective g'}
    let Fiber (g' : injB') := {x : S // (p ^ m) • x.1 ∉ g'.1.range}
    let eSig : {g : B →+ G // Function.Injective g} ≃ Σ g' : injB', Fiber g' :=
      { toFun := fun g =>
          ⟨⟨g.1.comp inLeft, g.2.comp hinLeft_inj⟩,
           ⟨⟨g.1 (extB 0 1), by
              rw [mem_kerNsmul, ← map_nsmul]
              have h0 : (p ^ (m + 1)) • extB 0 1 = 0 := by
                change ((p ^ (m + 1)) • (extB 0 1 : (l : Fin (k + 1)) → ZMod (p ^ (e l + 1))) :
                  (l : Fin (k + 1)) → ZMod (p ^ (e l + 1))) = 0
                ext i
                rw [Pi.smul_apply, Pi.zero_apply]
                refine Fin.lastCases ?_ (fun j => ?_) i
                · rw [hextB_last, nsmul_eq_mul, mul_one, ZMod.natCast_self]
                · rw [hextB_cast]
                  change (p ^ (m + 1)) • (0 : ZMod (p ^ (e' j + 1))) = 0
                  exact smul_zero _
              rw [h0, map_zero]⟩,
            by
              intro hmem
              obtain ⟨b', hb'⟩ := hmem
              have h1 : (p ^ m) • extB 0 1 = extB 0 ((p ^ m : ℕ) : ZMod (p ^ (m + 1))) := by
                change ((p ^ m) • (extB 0 1 : (l : Fin (k + 1)) → ZMod (p ^ (e l + 1))) :
                  (l : Fin (k + 1)) → ZMod (p ^ (e l + 1))) =
                  (extB 0 ((p ^ m : ℕ) : ZMod (p ^ (m + 1))) : (l : Fin (k + 1)) → ZMod (p ^ (e l + 1)))
                ext i
                rw [Pi.smul_apply]
                refine Fin.lastCases ?_ (fun j => ?_) i
                · rw [hextB_last, hextB_last, nsmul_eq_mul, mul_one]
                · rw [hextB_cast, hextB_cast]
                  change (p ^ m) • (0 : ZMod (p ^ (e' j + 1))) = (0 : ZMod (p ^ (e' j + 1)))
                  exact smul_zero _
              have heq_g : g.1 (extB b' 0) = g.1 (extB 0 ((p ^ m : ℕ) : ZMod (p ^ (m + 1)))) := by
                calc g.1 (extB b' 0)
                    = (g.1.comp inLeft) b' := rfl
                  _ = (p ^ m) • g.1 (extB 0 1) := hb'
                  _ = g.1 ((p ^ m) • extB 0 1) := (map_nsmul g.1 _ _).symm
                  _ = g.1 (extB 0 ((p ^ m : ℕ) : ZMod (p ^ (m + 1)))) := by rw [h1]
              have heq_b := congrFun (g.2 heq_g) (Fin.last k)
              rw [hextB_last, hextB_last] at heq_b
              have hdvd : p ^ (m + 1) ∣ p ^ m :=
                (ZMod.natCast_eq_zero_iff (p ^ m) (p ^ (m + 1))).mp heq_b.symm
              have hle : p ^ (m + 1) ≤ p ^ m := Nat.le_of_dvd (pow_pos hp.pos m) hdvd
              have hlt : p ^ m < p ^ (m + 1) := Nat.pow_lt_pow_right hp.one_lt (by omega)
              omega⟩⟩
        invFun := fun ⟨⟨g', hg'⟩, ⟨⟨x, hx⟩, hnot⟩⟩ =>
          ⟨{ toFun := fun b => g' (fun i => b i.castSucc) + (b (Fin.last k)).val • x
             map_zero' := by
               change g' 0 + (0 : ZMod (p ^ (m + 1))).val • x = 0
               rw [map_zero, ZMod.val_zero, zero_smul, add_zero]
             map_add' := fun b₁ b₂ => by
               have h1 : g' (fun i => (b₁ + b₂) i.castSucc) =
                   g' (fun i => b₁ i.castSucc) + g' (fun i => b₂ i.castSucc) :=
                 map_add g' (fun i : Fin k => b₁ i.castSucc) (fun i : Fin k => b₂ i.castSucc)
               have h2 : ((b₁ + b₂) (Fin.last k)).val • x =
                   (b₁ (Fin.last k)).val • x + (b₂ (Fin.last k)).val • x :=
                 nsmul_zmod_val_add hx (b₁ (Fin.last k)) (b₂ (Fin.last k))
               rw [h1, h2]
               abel },
           by
             intro b₁ b₂ hEq
             have hb : g' (fun i => (b₁ - b₂) i.castSucc) + ((b₁ - b₂) (Fin.last k)).val • x = 0 := by
               have h1 : g' (fun i => (b₁ - b₂) i.castSucc) =
                   g' (fun i => b₁ i.castSucc) - g' (fun i => b₂ i.castSucc) :=
                 map_sub g' (fun i : Fin k => b₁ i.castSucc) (fun i : Fin k => b₂ i.castSucc)
               have h2 : ((b₁ - b₂) (Fin.last k)).val • x + (b₂ (Fin.last k)).val • x =
                   (b₁ (Fin.last k)).val • x := by
                 have hsub : (b₁ - b₂) (Fin.last k) + b₂ (Fin.last k) = b₁ (Fin.last k) :=
                   sub_add_cancel (b₁ (Fin.last k)) (b₂ (Fin.last k))
                 rw [← nsmul_zmod_val_add hx ((b₁ - b₂) (Fin.last k)) (b₂ (Fin.last k)), hsub]
               have h3 : ((b₁ - b₂) (Fin.last k)).val • x =
                   (b₁ (Fin.last k)).val • x - (b₂ (Fin.last k)).val • x :=
                 eq_sub_of_add_eq h2
               rw [h1, h3]
               have hEq' : g' (fun i => b₁ i.castSucc) + (b₁ (Fin.last k)).val • x =
                   g' (fun i => b₂ i.castSucc) + (b₂ (Fin.last k)).val • x := hEq
               have hdiff : (g' (fun i => b₁ i.castSucc) + (b₁ (Fin.last k)).val • x) -
                   (g' (fun i => b₂ i.castSucc) + (b₂ (Fin.last k)).val • x) = 0 := sub_eq_zero.mpr hEq'
               rw [← hdiff]
               abel
             suffices hsub0 : b₁ - b₂ = 0 from sub_eq_zero.mp hsub0
             set b := b₁ - b₂
             have hmem : (b (Fin.last k)).val • x ∈ g'.range := by
               refine ⟨-(fun i : Fin k => b i.castSucc), ?_⟩
               rw [map_neg]
               exact (eq_neg_of_add_eq_zero_right hb).symm
             have hcz : (b (Fin.last k)).val = 0 := by
               by_contra hcne
               have hcpos : 0 < (b (Fin.last k)).val := Nat.pos_of_ne_zero hcne
               have hclt : (b (Fin.last k)).val < p ^ (m + 1) := (b (Fin.last k)).val_lt
               exact hnot (pow_smul_mem_of_lt p g'.range m _ hcpos hclt x hx hmem)
             have hblast : b (Fin.last k) = 0 :=
               ZMod.val_injective (p ^ (m + 1)) (by rw [hcz, ZMod.val_zero])
             have hb'0 : (fun i : Fin k => b i.castSucc) = 0 := by
               apply hg'
               rw [map_zero]
               simpa [hcz] using hb
             ext i
             refine Fin.lastCases ?_ (fun j => ?_) i
             · exact hblast
             · exact congrFun hb'0 j⟩
        left_inv := fun ⟨g, hg⟩ => by
          apply Subtype.ext
          apply AddMonoidHom.ext
          intro b
          change g (extB (fun i => b i.castSucc) 0) + (b (Fin.last k)).val • g (extB 0 1) = g b
          rw [← map_nsmul, ← map_add]
          congr 1
          change ((extB (fun i => b i.castSucc) 0 : (i : Fin (k + 1)) → ZMod (p ^ (e i + 1))) +
              (b (Fin.last k)).val • (extB 0 1 : (i : Fin (k + 1)) → ZMod (p ^ (e i + 1)))) =
            (b : (i : Fin (k + 1)) → ZMod (p ^ (e i + 1)))
          ext i
          rw [Pi.add_apply, Pi.smul_apply]
          refine Fin.lastCases ?_ (fun j => ?_) i
          · rw [hextB_last, hextB_last, zero_add, zmod_val_nsmul_one]
          · rw [hextB_cast, hextB_cast]
            change b j.castSucc + (b (Fin.last k)).val • (0 : ZMod (p ^ (e' j + 1))) = b j.castSucc
            rw [smul_zero, add_zero]
        right_inv := fun ⟨⟨g', hg'⟩, ⟨⟨x, hx⟩, hnot⟩⟩ => by
          suffices h1 : _ from Sigma.ext h1 (by
            refine (Subtype.heq_iff_coe_eq (fun y => ?_)).mpr ?_
            · exact Iff.of_eq (congrArg (fun f : injB' => p ^ m • (y : G) ∉ f.1.range) h1)
            · apply Subtype.ext
              change g' (fun i => extB 0 1 i.castSucc) + (extB 0 1 (Fin.last k)).val • x = x
              have h0 : (fun i : Fin k => extB 0 1 i.castSucc) = 0 := by
                ext i; exact hextB_cast 0 1 i
              rw [h0, map_zero, zero_add, hextB_last, zmod_val_one_of_two_le hm_pow_ge2, one_nsmul])
          apply Subtype.ext
          apply AddMonoidHom.ext
          intro b'
          change g' (fun i => extB b' 0 i.castSucc) + (extB b' 0 (Fin.last k)).val • x = g' b'
          simp [hextB_cast, hextB_last] }
    have hfiber_card : ∀ g' : injB',
        Nat.card (Fiber g') =
          Nat.card (kerNsmul G (p ^ (m + 1))) - p ^ k * Nat.card (kerNsmul G (p ^ m)) := by
      intro g'
      let ψ : S →+ G :=
        { toFun := fun x => (p ^ m) • x.1
          map_zero' := by simp
          map_add' := fun x y => by simp [smul_add] }
      let Bad : AddSubgroup S := g'.1.range.comap ψ
      have hcompl : Nat.card (Fiber g') + Nat.card Bad = Nat.card S := by
        simpa [Fiber, Bad, ψ] using nat_card_subtype_add_compl (fun x : S => ψ x ∈ g'.1.range)
      let I : AddSubgroup G := g'.1.range ⊓ ψ.range
      let ψ' : Bad →+ I :=
        { toFun := fun x => ⟨ψ x.1, ⟨x.2, ⟨x.1, rfl⟩⟩⟩
          map_zero' := by apply Subtype.ext; exact map_zero ψ
          map_add' := fun x y => by apply Subtype.ext; exact map_add ψ x.1 y.1 }
      have hψ'_surj : Function.Surjective ψ' := by
        rintro ⟨y, hy1, ⟨x, rfl⟩⟩
        exact ⟨⟨x, hy1⟩, Subtype.ext rfl⟩
      have hker_eq : Nat.card ψ'.ker = Nat.card (kerNsmul G (p ^ m)) := by
        let eK : ψ'.ker ≃ kerNsmul G (p ^ m) :=
          { toFun := fun x => ⟨x.1.1.1, by
              have h0 : (p ^ m) • x.1.1.1 = 0 := congrArg Subtype.val x.2
              exact mem_kerNsmul.mpr h0⟩
            invFun := fun y =>
              ⟨⟨⟨y.1, by
                  rw [mem_kerNsmul, pow_succ', mul_nsmul_assoc, mem_kerNsmul.mp y.2, smul_zero]⟩,
                by
                  change (p ^ m) • y.1 ∈ g'.1.range
                  rw [mem_kerNsmul.mp y.2]
                  exact g'.1.range.zero_mem⟩,
               Subtype.ext (mem_kerNsmul.mp y.2)⟩
            left_inv := fun _ => Subtype.ext (Subtype.ext (Subtype.ext rfl))
            right_inv := fun _ => Subtype.ext rfl }
        exact Nat.card_congr eK
      have hI_eq : I = g'.1.range ⊓ kerNsmul G p := by
        apply le_antisymm
        · rintro y ⟨hy1, ⟨x, rfl⟩⟩
          refine ⟨hy1, ?_⟩
          change p • ((p ^ m) • x.1) = 0
          rw [← mul_nsmul_assoc, ← pow_succ']
          exact mem_kerNsmul.mp x.2
        · rintro y ⟨⟨b', rfl⟩, hyp⟩
          refine ⟨⟨b', rfl⟩, ?_⟩
          have hb'p : p • b' = 0 := g'.2 (by rw [map_nsmul, map_zero]; exact mem_kerNsmul.mp hyp)
          let w : B' := fun i =>
            (((b' i).val / p ^ (e' i) * p ^ (e' i - m) : ℕ) : ZMod (p ^ (e' i + 1)))
          have hwm : (p ^ m) • w = b' := by
            ext i
            have hi : p • b' i = 0 := congrFun hb'p i
            have hcast : ((p * (b' i).val : ℕ) : ZMod (p ^ (e' i + 1))) = 0 := by
              rw [Nat.cast_mul, ZMod.natCast_zmod_val, ← nsmul_eq_mul]
              exact hi
            have hdvd1 : p * p ^ (e' i) ∣ p * (b' i).val := by
              rw [← pow_succ']
              exact (ZMod.natCast_eq_zero_iff _ _).mp hcast
            have hdvd2 : p ^ (e' i) ∣ (b' i).val :=
              (Nat.mul_dvd_mul_iff_left hp.pos).mp hdvd1
            change (p ^ m) • (((b' i).val / p ^ (e' i) * p ^ (e' i - m) : ℕ) :
              ZMod (p ^ (e' i + 1))) = b' i
            rw [nsmul_eq_mul, ← Nat.cast_mul]
            have hmul : p ^ m * ((b' i).val / p ^ (e' i) * p ^ (e' i - m)) = (b' i).val := by
              calc p ^ m * ((b' i).val / p ^ (e' i) * p ^ (e' i - m))
                  = ((b' i).val / p ^ (e' i)) * (p ^ m * p ^ (e' i - m)) := by ring
                _ = ((b' i).val / p ^ (e' i)) * p ^ (e' i) := by
                    rw [← pow_add, Nat.add_sub_of_le (hm_le i)]
                _ = (b' i).val := Nat.div_mul_cancel hdvd2
            rw [hmul, ZMod.natCast_zmod_val]
          refine ⟨⟨g'.1 w, ?_⟩, ?_⟩
          · rw [mem_kerNsmul, pow_succ', mul_nsmul_assoc, ← map_nsmul, hwm]
            exact mem_kerNsmul.mp hyp
          · change (p ^ m) • g'.1 w = g'.1 b'
            rw [← map_nsmul, hwm]
      have hI_to : ∀ y : G, y ∈ I → y ∈ g'.1.range ∧ y ∈ kerNsmul G p := by
        intro y hy
        rw [hI_eq] at hy
        exact hy
      have hI_card : Nat.card I = p ^ k := by
        let eI1 : kerNsmul B' p ≃ I :=
          { toFun := fun b' => ⟨g'.1 b'.1, by
              rw [hI_eq]
              exact ⟨⟨b'.1, rfl⟩, show p • g'.1 b'.1 = 0 by rw [← map_nsmul, mem_kerNsmul.mp b'.2, map_zero]⟩⟩
            invFun := fun y =>
              ⟨Classical.choose (hI_to y.1 y.2).1, by
                rw [mem_kerNsmul]
                apply g'.2
                rw [map_nsmul, map_zero, Classical.choose_spec (hI_to y.1 y.2).1]
                exact mem_kerNsmul.mp (hI_to y.1 y.2).2⟩
            left_inv := fun b' => by
              apply Subtype.ext
              apply g'.2
              have hy : g'.1 b'.1 ∈ I := by
                rw [hI_eq]
                exact ⟨⟨b'.1, rfl⟩,
                  show p • g'.1 b'.1 = 0 by rw [← map_nsmul, mem_kerNsmul.mp b'.2, map_zero]⟩
              exact Classical.choose_spec (hI_to (g'.1 b'.1) hy).1
            right_inv := fun y => Subtype.ext (Classical.choose_spec (hI_to y.1 y.2).1) }
        let eI2 : kerNsmul B' p ≃ ((i : Fin k) → kerNsmul (ZMod (p ^ (e' i + 1))) p) :=
          { toFun := fun b' i => ⟨b'.1 i, mem_kerNsmul.mpr (congrFun (mem_kerNsmul.mp b'.2) i)⟩
            invFun := fun z => ⟨fun i => (z i).1, by rw [mem_kerNsmul]; ext i; exact mem_kerNsmul.mp (z i).2⟩
            left_inv := fun _ => Subtype.ext rfl
            right_inv := fun _ => by ext i; rfl }
        rw [← Nat.card_congr eI1, Nat.card_congr eI2, nat_card_pi_fin]
        calc ∏ i : Fin k, Nat.card (kerNsmul (ZMod (p ^ (e' i + 1))) p)
            = ∏ i : Fin k, Nat.gcd (p ^ (e' i + 1)) p :=
              Finset.prod_congr rfl fun i _ =>
                card_zmod_ker_eq_gcd (p ^ (e' i + 1)) p (pow_pos hp.pos _) hp.pos
          _ = ∏ _i : Fin k, p := by
              refine Finset.prod_congr rfl fun i _ => ?_
              exact Nat.gcd_eq_right (dvd_pow_self p (Nat.succ_ne_zero _))
          _ = p ^ k := by simp
      have hBad_card : Nat.card Bad = p ^ k * Nat.card (kerNsmul G (p ^ m)) := by
        rw [card_domain_eq_card_codomain_mul_ker ψ' hψ'_surj, hI_card, hker_eq]
      dsimp only [S] at hcompl
      rw [hBad_card] at hcompl
      exact Nat.eq_sub_of_add_eq hcompl
    have hcard_sig :
        Nat.card (Σ g' : injB', Fiber g') =
          Nat.card injB' * (Nat.card (kerNsmul G (p ^ (m + 1))) -
            p ^ k * Nat.card (kerNsmul G (p ^ m))) := by
      haveI : ∀ i : Fin k, NeZero (p ^ (e' i + 1)) := fun i => ⟨pow_ne_zero _ hp.ne_zero⟩
      haveI : Finite (B' →+ G) := Finite.of_injective DFunLike.coe DFunLike.coe_injective
      haveI : Finite injB' := Subtype.finite
      haveI : Fintype injB' := Fintype.ofFinite injB'
      haveI : ∀ g' : injB', Fintype (Fiber g') := fun g' => Fintype.ofFinite (Fiber g')
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_sigma]
      calc ∑ g' : injB', Fintype.card (Fiber g')
          = ∑ g' : injB', Nat.card (Fiber g') :=
            Finset.sum_congr rfl fun g' _ => (Nat.card_eq_fintype_card).symm
        _ = ∑ _g' : injB', (Nat.card (kerNsmul G (p ^ (m + 1))) -
              p ^ k * Nat.card (kerNsmul G (p ^ m))) :=
            Finset.sum_congr rfl fun g' _ => hfiber_card g'
        _ = Fintype.card injB' * (Nat.card (kerNsmul G (p ^ (m + 1))) -
              p ^ k * Nat.card (kerNsmul G (p ^ m))) := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    rw [Nat.card_congr eSig, hcard_sig, ih e' he', Fin.prod_univ_castSucc]
    rfl

private lemma ofMul_pow_eq_nsmul {A : Type*} [CommGroup A] (m : ℕ) (x : A) :
    m • Additive.ofMul x = Additive.ofMul (x ^ m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [succ_nsmul, ih, pow_succ]
    rfl

private lemma kerPow_card_eq_kerNsmul_card (A : Type) [CommGroup A] (m : ℕ) :
    Nat.card (powMonoidHom m : A →* A).ker = Nat.card (kerNsmul (Additive A) m) := by
  let e : (powMonoidHom m : A →* A).ker ≃ kerNsmul (Additive A) m :=
    { toFun := fun x => ⟨Additive.ofMul x.1, by
        rw [mem_kerNsmul, ofMul_pow_eq_nsmul]
        have hx : x.1 ^ m = 1 := x.2
        rw [hx]
        rfl⟩
      invFun := fun y => ⟨Additive.toMul y.1, by
        have hy : m • y.1 = 0 := y.2
        have h1 : Additive.ofMul ((Additive.toMul y.1) ^ m) = Additive.ofMul (1 : A) := by
          rw [← ofMul_pow_eq_nsmul]
          exact hy
        exact Additive.ofMul.injective h1⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Subtype.ext rfl }
  exact Nat.card_congr e

private lemma surj_mul_card_eq_add_card (A B : Type) [CommGroup A] [CommGroup B] :
    Nat.card {f : A →* B // Function.Surjective f} =
      Nat.card {f : Additive A →+ Additive B // Function.Surjective f} := by
  let e : {f : A →* B // Function.Surjective f} ≃
      {f : Additive A →+ Additive B // Function.Surjective f} :=
    { toFun := fun f =>
        ⟨{ toFun := fun x => Additive.ofMul (f.1 (Additive.toMul x))
           map_zero' := by exact congrArg Additive.ofMul f.1.map_one
           map_add' := fun x y => by exact congrArg Additive.ofMul (f.1.map_mul _ _) },
         fun y => by
           obtain ⟨a, ha⟩ := f.2 (Additive.toMul y)
           exact ⟨Additive.ofMul a, congrArg Additive.ofMul ha⟩⟩
      invFun := fun g =>
        ⟨{ toFun := fun x => Additive.toMul (g.1 (Additive.ofMul x))
           map_one' := by exact congrArg Additive.toMul g.1.map_zero
           map_mul' := fun x y => by exact congrArg Additive.toMul (g.1.map_add _ _) },
         fun b => by
           obtain ⟨a, ha⟩ := g.2 (Additive.ofMul b)
           exact ⟨Additive.toMul a, congrArg Additive.toMul ha⟩⟩
      left_inv := fun _ => Subtype.ext (by ext x; rfl)
      right_inv := fun _ => Subtype.ext (by ext x; rfl) }
  exact Nat.card_congr e

end CohenLenstraH2Proof

open CohenLenstraH2Proof in
theorem OMA.solution :
    OMA.R_CohenLenstraHeuristics_cohen_lenstra_imaginary_quadratic_p_sylow_conjecture_R2_H1_R1.H2 := by
  classical
  intro p _ _ B hB hg
  letI : Finite B := hB
  haveI : Fintype B := Fintype.ofFinite B
  haveI : Finite (Additive B) := Finite.of_equiv B Additive.ofMul
  have hp : p.Prime := Fact.out
  obtain ⟨r, d, hd, ⟨eB⟩⟩ := exists_fin_prod_zmod (Additive B)
  obtain ⟨K, hcardB⟩ := IsPGroup.iff_card.mp hg
  have hB_kill : ∀ b : Additive B, (p ^ K) • b = 0 := by
    intro b
    have hpow : (Additive.toMul b) ^ (p ^ K) = 1 := by
      have hc : Fintype.card B = p ^ K := by rwa [← Nat.card_eq_fintype_card]
      rw [← hc]
      exact pow_card_eq_one
    have h1 : (p ^ K) • Additive.ofMul (Additive.toMul b) = Additive.ofMul ((Additive.toMul b) ^ (p ^ K)) :=
      ofMul_pow_eq_nsmul (p ^ K) (Additive.toMul b)
    rw [hpow] at h1
    exact h1
  have hd_pow : ∀ i : Fin r, ∃ a : ℕ, d i = p ^ (a + 1) := by
    intro i
    haveI : NeZero (d i) := ⟨by have := hd i; omega⟩
    let x0 : Additive B := eB.symm (Pi.single i (1 : ZMod (d i)))
    have h1 : (p ^ K) • eB x0 = 0 := by rw [← map_nsmul, hB_kill x0, map_zero]
    have h2 := congrFun h1 i
    simp only [x0, eB.apply_symm_apply, Pi.smul_apply, Pi.single_eq_same,
      nsmul_eq_mul, mul_one, Pi.zero_apply] at h2
    have hdvd : d i ∣ p ^ K := (ZMod.natCast_eq_zero_iff (p ^ K) (d i)).mp h2
    obtain ⟨m, _, hm⟩ := (Nat.dvd_prime_pow hp).mp hdvd
    have hm_pos : 1 ≤ m := by
      by_contra h0
      have : m = 0 := by omega
      rw [this, pow_zero] at hm
      have := hd i
      omega
    exact ⟨m - 1, by rw [Nat.sub_add_cancel hm_pos]; exact hm⟩
  choose a_raw ha_raw using hd_pow
  obtain ⟨σ, hσ⟩ := exists_perm_antitone r a_raw
  let e : Fin r → ℕ := a_raw ∘ σ
  let B0 := (i : Fin r) → ZMod (p ^ (e i + 1))
  let eCast : ((i : Fin r) → ZMod (d i)) ≃+ ((i : Fin r) → ZMod (p ^ (a_raw i + 1))) :=
    { toFun := fun x i => (zmodAddEquivOfEq (ha_raw i)) (x i)
      invFun := fun y i => (zmodAddEquivOfEq (ha_raw i)).symm (y i)
      left_inv := fun x => funext fun i => (zmodAddEquivOfEq (ha_raw i)).symm_apply_apply (x i)
      right_inv := fun y => funext fun i => (zmodAddEquivOfEq (ha_raw i)).apply_symm_apply (y i)
      map_add' := fun x₁ x₂ => funext fun i => map_add (zmodAddEquivOfEq (ha_raw i)) (x₁ i) (x₂ i) }
  let ePerm : ((i : Fin r) → ZMod (p ^ (a_raw i + 1))) ≃+ B0 :=
    { toEquiv := Equiv.piCongrLeft' (fun i => ZMod (p ^ (a_raw i + 1))) σ.symm
      map_add' := fun _ _ => rfl }
  let eB0 : Additive B ≃+ B0 := eB.trans (eCast.trans ePerm)
  refine ⟨r, e, hσ, ?_⟩
  intro A _ _
  haveI : Finite (Additive A) := Finite.of_equiv A Additive.ofMul
  let N : ℕ := 1 + Finset.univ.sup e
  have heN : ∀ i : Fin r, e i + 1 ≤ N := fun i => by
    have hle : e i ≤ Finset.univ.sup e := Finset.le_sup (Finset.mem_univ i)
    dsimp only [N]
    omega
  let eSurj : {f : Additive A →+ Additive B // Function.Surjective f} ≃
      {f : Additive A →+ B0 // Function.Surjective f} :=
    { toFun := fun f => ⟨eB0.toAddMonoidHom.comp f.1, eB0.surjective.comp f.2⟩
      invFun := fun g => ⟨eB0.symm.toAddMonoidHom.comp g.1, eB0.symm.surjective.comp g.2⟩
      left_inv := fun f => Subtype.ext (by ext x; simp)
      right_inv := fun g => Subtype.ext (by ext x; simp) }
  obtain ⟨eDual⟩ := surj_equiv_dual_inj p (Additive A) r e N heN
  haveI : NeZero (p ^ N) := ⟨pow_ne_zero _ hp.ne_zero⟩
  haveI : Finite (Additive A →+ ZMod (p ^ N)) :=
    Finite.of_injective DFunLike.coe DFunLike.coe_injective
  rw [surj_mul_card_eq_add_card A B, Nat.card_congr eSurj, Nat.card_congr eDual,
    card_inj_pi_zmod p (Additive A →+ ZMod (p ^ N)) r e hσ]
  refine Finset.prod_congr rfl fun i _ => ?_
  have h1 : e i ≤ N := by have := heN i; omega
  rw [card_dual_ker_eq_card_ker p (Additive A) (heN i),
    card_dual_ker_eq_card_ker p (Additive A) h1]
  dsimp only
  rw [kerPow_card_eq_kerNsmul_card A (p ^ (e i + 1)),
    kerPow_card_eq_kerNsmul_card A (p ^ (e i))]
