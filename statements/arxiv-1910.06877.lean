import Mathlib

/-!
# Pullback decomposition and tame l-adic completion of a local field's unit group

Source: https://arxiv.org/abs/1910.06877 (Lemma \ref{keylemma} in `main.tex`).

The paper states that for a non-archimedean local field `K` with residue field `F` of
characteristic `p` and `l`-adic completion `K^{×(l)} = lim_n K^× / (K^×)^{l^n}`:
1. The natural map from `K^×` to the pullback (the paper writes "pushout", while the displayed
   arrows point into `∏_l ℤ_l`, so it is a fiber product / pullback) of
   `∏_l K^{×(l)} → ∏_l ℤ_l ← ℤ` is an isomorphism.
2. For `l ≠ p`, there is a short exact sequence `0 → (F^×)_{l-torsion} → K^{×(l)} → ℤ_l → 0`.

Conventions mapped to Mathlib:
- `M` represents `K^×` as a `CommGroup`, and `val : M →* Multiplicative ℤ` is the surjective
  discrete valuation homomorphism with kernel `U = val.ker` representing `O_K^×`.
- For a non-archimedean local field, `O_K^×` is a compact Hausdorff totally disconnected
  topological abelian group (profinite abelian group). Part (1) holds at this exact generality.
- For a prime `l`, `padicComp l A` is the inverse limit `lim_n A / A^{l^n}` along the natural
  quotient maps `A / A^{l^(n+1)} → A / A^{l^n}`, with canonical map `toPadicComp l A` and
  functorial map `padicCompMap l f`. We also state the canonical isomorphism
  `padicComp l (Multiplicative ℤ) ≃* Multiplicative ℤ_[l]` identifying the `l`-adic completion
  of `ℤ` with `PadicInt l`.
- For Part (2), the residue map `O_K^× →* F^×` is abstracted to a surjective homomorphism
  `res : U →* F_u` onto a finite abelian group `F_u` whose kernel `U_1` (the principal units,
  a pro-`p` group) is `l`-divisible (`∀ u ∈ res.ker, ∃ v ∈ res.ker, v ^ l = u`, which holds
  for every prime `l ≠ p`). `lTorsion l F_u` is the subgroup `{ x : F_u | ∃ k : ℕ, x ^ l ^ k = 1 }`.
- Not formalized here: the concrete construction of `K^×` and `O_K^×` from a finite extension of
  `ℚ_p` or `𝔽_p((t))`; instead the theorem is proved for every split valuation sequence with
  profinite unit group and `l`-divisible kernel of the residue map.

Credit: @yhay81
-/

namespace OMA.S_arxiv_1910_06877

/-- The subgroup of `l ^ n`-th powers in a commutative group `A`. -/
def powSubgroup (l n : ℕ) (A : Type) [CommGroup A] : Subgroup A :=
  (powMonoidHom (l ^ n) : A →* A).range

/-- Inclusion `A^{l^(n+1)} ≤ A^{l^n}`. -/
def powSubgroup_le_succ (l n : ℕ) (A : Type) [CommGroup A] :
    powSubgroup l (n + 1) A ≤ powSubgroup l n A := by
  rintro _ ⟨a, rfl⟩
  refine ⟨a ^ l, ?_⟩
  change (a ^ l) ^ l ^ n = a ^ l ^ (n + 1)
  rw [← pow_mul, ← pow_succ']

/-- The `l`-adic completion `lim_n A / A^{l^n}` of a commutative group `A`. -/
def padicComp (l : ℕ) (A : Type) [CommGroup A] : Type :=
  { f : ∀ n : ℕ, A ⧸ powSubgroup l n A //
    ∀ n : ℕ, QuotientGroup.map (powSubgroup l (n + 1) A) (powSubgroup l n A)
      (MonoidHom.id A) (powSubgroup_le_succ l n A) (f (n + 1)) = f n }

/-- `CommGroup` structure on `padicComp l A` (componentwise operations). -/
abbrev padicCompCommGroup (l : ℕ) (A : Type) [CommGroup A] : CommGroup (padicComp l A) where
  mul x y := ⟨fun n => x.1 n * y.1 n, fun n => by rw [map_mul, x.2 n, y.2 n]⟩
  one := ⟨fun _ => 1, fun _ => map_one _⟩
  inv x := ⟨fun n => (x.1 n)⁻¹, fun n => by rw [map_inv, x.2 n]⟩
  mul_assoc x y z := Subtype.ext (funext fun n => mul_assoc _ _ _)
  one_mul x := Subtype.ext (funext fun n => one_mul _)
  mul_one x := Subtype.ext (funext fun n => mul_one _)
  inv_mul_cancel x := Subtype.ext (funext fun n => inv_mul_cancel _)
  mul_comm x y := Subtype.ext (funext fun n => mul_comm _ _)

/-- The canonical homomorphism `A →* padicComp l A`. -/
def toPadicComp (l : ℕ) (A : Type) [CommGroup A] :
    @MonoidHom A (padicComp l A) _ (padicCompCommGroup l A).toMulOne :=
  let _ := padicCompCommGroup l A
  { toFun := fun a => ⟨fun _ => QuotientGroup.mk a, fun _ => rfl⟩
    map_one' := Subtype.ext (funext fun _ => rfl)
    map_mul' := fun _ _ => Subtype.ext (funext fun _ => rfl) }

/-- Functoriality of `padicComp l` on group homomorphisms. -/
def padicCompMap (l : ℕ) {A B : Type} [CommGroup A] [CommGroup B] (g : A →* B) :
    @MonoidHom (padicComp l A) (padicComp l B)
      (padicCompCommGroup l A).toMulOne (padicCompCommGroup l B).toMulOne :=
  let _ := padicCompCommGroup l A
  let _ := padicCompCommGroup l B
  have hle : ∀ n : ℕ, powSubgroup l n A ≤ (powSubgroup l n B).comap g := by
    intro n _ h
    rcases h with ⟨a, rfl⟩
    exact ⟨g a, (map_pow g a (l ^ n)).symm⟩
  { toFun := fun x =>
      ⟨fun n => QuotientGroup.map (powSubgroup l n A) (powSubgroup l n B) g (hle n) (x.1 n),
       fun n => by
         dsimp only
         have hx := x.2 n
         rw [← hx]
         generalize x.1 (n + 1) = q
         induction q using QuotientGroup.induction_on with
         | H a => rfl⟩
    map_one' := Subtype.ext (funext fun _ => map_one _)
    map_mul' := fun _ _ => Subtype.ext (funext fun _ => map_mul _ _ _) }

/-- The pullback subgroup of `(∏_l padicComp l M) × Multiplicative ℤ` over `∏_l padicComp l ℤ`. -/
def pullbackSubgroup {M : Type} [CommGroup M] (val : M →* Multiplicative ℤ) :
    @Subgroup ((∀ l : Nat.Primes, padicComp l.1 M) × Multiplicative ℤ)
      (@Prod.instGroup _ _
        (@Pi.group _ _ fun l => (padicCompCommGroup l.1 M).toGroup) inferInstance) :=
  let _ : ∀ l : Nat.Primes, CommGroup (padicComp l.1 M) := fun l => padicCompCommGroup l.1 M
  let _ : ∀ l : Nat.Primes, CommGroup (padicComp l.1 (Multiplicative ℤ)) :=
    fun l => padicCompCommGroup l.1 (Multiplicative ℤ)
  { carrier := { p | ∀ l : Nat.Primes,
      padicCompMap l.1 val (p.1 l) = toPadicComp l.1 (Multiplicative ℤ) p.2 }
    one_mem' := fun l => by
      change padicCompMap l.1 val 1 = toPadicComp l.1 (Multiplicative ℤ) 1
      rw [map_one, map_one]
    mul_mem' := fun {p q} hp hq l => by
      change padicCompMap l.1 val (p.1 l * q.1 l) =
        toPadicComp l.1 (Multiplicative ℤ) (p.2 * q.2)
      rw [map_mul, map_mul, hp l, hq l]
    inv_mem' := fun {p} hp l => by
      change padicCompMap l.1 val (p.1 l)⁻¹ =
        toPadicComp l.1 (Multiplicative ℤ) p.2⁻¹
      rw [map_inv, map_inv, hp l] }

/-- The canonical map from `M` into the pullback subgroup. -/
def toPullbackHom {M : Type} [CommGroup M] (val : M →* Multiplicative ℤ) :
    let _ : Group ((∀ l : Nat.Primes, padicComp l.1 M) × Multiplicative ℤ) :=
      @Prod.instGroup _ _
        (@Pi.group _ _ fun l => (padicCompCommGroup l.1 M).toGroup) inferInstance
    M →* pullbackSubgroup val :=
  let _ : ∀ l : Nat.Primes, CommGroup (padicComp l.1 M) := fun l => padicCompCommGroup l.1 M
  { toFun := fun m =>
      ⟨(fun l => toPadicComp l.1 M m, val m), fun l => by
        change padicCompMap l.1 val (toPadicComp l.1 M m) = toPadicComp l.1 (Multiplicative ℤ) (val m)
        exact Subtype.ext (funext fun _ => rfl)⟩
    map_one' := Subtype.ext (Prod.ext (funext fun l => map_one (toPadicComp l.1 M)) (map_one val))
    map_mul' := fun x y =>
      Subtype.ext (Prod.ext (funext fun l => map_mul (toPadicComp l.1 M) x y) (map_mul val x y)) }

/-- The `l`-primary torsion subgroup `{ x ∈ F_u | ∃ k, x ^ (l ^ k) = 1 }`. -/
def lTorsion (l : ℕ) (F_u : Type) [CommGroup F_u] : Subgroup F_u where
  carrier := { x | ∃ k : ℕ, x ^ l ^ k = 1 }
  one_mem' := ⟨0, by simp⟩
  mul_mem' := by
    rintro x y ⟨k, hk⟩ ⟨m, hm⟩
    refine ⟨max k m, ?_⟩
    rw [mul_pow]
    have hx : x ^ l ^ max k m = 1 := by
      rw [show max k m = k + (max k m - k) from by omega, pow_add, pow_mul, hk, one_pow]
    have hy : y ^ l ^ max k m = 1 := by
      rw [show max k m = m + (max k m - m) from by omega, pow_add, pow_mul, hm, one_pow]
    rw [hx, hy, mul_one]
  inv_mem' := by
    rintro x ⟨k, hk⟩
    exact ⟨k, by rw [inv_pow, hk, inv_one]⟩

theorem main :
    ∀ (M : Type) [CommGroup M] (val : M →* Multiplicative ℤ),
      Function.Surjective val →
      ∀ [TopologicalSpace val.ker] [IsTopologicalGroup val.ker]
        [CompactSpace val.ker] [T2Space val.ker] [TotallyDisconnectedSpace val.ker],
        (∀ l : Nat.Primes,
          let _ : Fact l.1.Prime := ⟨l.2⟩
          ∃ e : @MulEquiv (padicComp l.1 (Multiplicative ℤ)) (Multiplicative ℤ_[l.1])
              (padicCompCommGroup l.1 (Multiplicative ℤ)).toMul inferInstance,
            ∀ z : ℤ, e (toPadicComp l.1 (Multiplicative ℤ) (Multiplicative.ofAdd z)) =
              Multiplicative.ofAdd (z : ℤ_[l.1])) ∧
        Function.Bijective (toPullbackHom val) ∧
        (∀ (l : Nat.Primes) (F_u : Type) [CommGroup F_u] [Fintype F_u]
           (res : val.ker →* F_u),
           Function.Surjective res →
           (∀ u ∈ res.ker, ∃ v ∈ res.ker, v ^ l.1 = u) →
           ∃ ι : @MonoidHom (lTorsion l.1 F_u) (padicComp l.1 M) _
               (padicCompCommGroup l.1 M).toMulOne,
             Function.Injective ι ∧
             (let _ := padicCompCommGroup l.1 M
              let _ := padicCompCommGroup l.1 (Multiplicative ℤ)
              ι.range = (padicCompMap l.1 val).ker) ∧
             Function.Surjective (padicCompMap l.1 val)) := by
  sorry

end OMA.S_arxiv_1910_06877
