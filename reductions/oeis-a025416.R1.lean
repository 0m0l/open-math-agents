import OMAStatements.S_oeis_a025416

/-!
Perry's descent conjecture. Compare @wzwzwz9394's desk note #2424132
on large representation counts. Here a modular pigeonhole argument
avoids Jacobi's formula and asymptotic error terms. H1 asks for
unbounded local density of four-square zeros. It implies r(m)/(m+1)
is unbounded. H2 asks only that the sequence is eventually defined.
Without H2 the conclusion is a dichotomy: genuine descents or missing
counts arbitrarily far out.
-/
namespace OMA.R_oeis_a025416_R1
open OMA.S_oeis_a025416

def H1 : Prop :=
  ∀ B : ℕ, ∃ M : ℕ, 0 < M ∧ B*M^3 <
    Nat.card {x : Fin 4 → ZMod M // ∑ i, (x i)^2 = 0}

def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, K ≤ n → ∃ m : ℕ, r m = n

theorem sorting {α : Type} [Fintype α] (m : ℕ) (v : α → Fin 4 → ℕ)
    (inj : Function.Injective v) (pos : ∀ a i, 0 < v a i)
    (norm : ∀ a, ∑ i, v a i ^ 2 = m) : Fintype.card α ≤ r m * 24 := by
  let reps :=
    ((Finset.Icc 1 m ×ˢ Finset.Icc 1 m ×ˢ Finset.Icc 1 m ×ˢ Finset.Icc 1 m).filter
      (fun x : ℕ × ℕ × ℕ × ℕ =>
        x.1 ≤ x.2.1 ∧ x.2.1 ≤ x.2.2.1 ∧ x.2.2.1 ≤ x.2.2.2 ∧
          x.1 ^ 2 + x.2.1 ^ 2 + x.2.2.1 ^ 2 + x.2.2.2 ^ 2 = m))
  let σ := fun a => Tuple.sort (v a)
  let w := fun a => v a ∘ σ a
  let t := fun a => (w a 0,w a 1,w a 2,w a 3)
  have mem (a) : t a ∈ reps := by
    have mono : Monotone (w a) := Tuple.monotone_sort _
    have e : ∑ i, w a i ^ 2 = m := (Equiv.sum_comp (σ a) (fun i => v a i ^ 2)).trans (norm a)
    have bd (i) : w a i ∈ Finset.Icc 1 m := by
      have g : w a i ^ 2 ≤ m := e ▸ Finset.single_le_sum (f := fun i => w a i ^ 2)
        (fun i _ => Nat.zero_le _) (Finset.mem_univ i)
      exact Finset.mem_Icc.mpr ⟨pos a _,by nlinarith⟩
    simp only [reps,t,Finset.mem_filter,Finset.mem_product]
    refine ⟨⟨bd _,bd _,bd _,bd _⟩,mono (by decide),mono (by decide),mono (by decide),?_⟩
    simpa [Fin.sum_univ_succ,add_assoc] using e
  let f : α → ↥(reps) × Equiv.Perm (Fin 4) := fun a => (⟨t a,mem a⟩,σ a)
  have hf : Function.Injective f := by
    intro a b h
    have hs : σ a = σ b := congrArg Prod.snd h
    have ht : t a = t b := congrArg (fun p => p.1.val) h
    simp only [t,Prod.mk.injEq] at ht
    have hw : w a = w b := by
      funext i
      fin_cases i
      · exact ht.1
      · exact ht.2.1
      · exact ht.2.2.1
      · exact ht.2.2.2
    apply inj
    funext i
    obtain ⟨j,rfl⟩ := (σ a).surjective i
    exact (congrFun hw j).trans (congrArg (v b) (congrArg (fun p : Equiv.Perm (Fin 4) => p j) hs.symm))
  have b := Fintype.card_le_of_injective f hf
  rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_perm,Fintype.card_fin] at b
  exact b

theorem spikes (h : H1) (C : ℕ) : ∃ m, C*(m+1) < r m := by
  classical
  obtain ⟨M,hm,hM⟩ := h (7000*C)
  let _ : NeZero M := ⟨hm.ne'⟩
  let Zeroes := {x : Fin 4 → ZMod M // ∑ i, (x i)^2 = 0}
  let u (x : Zeroes) (i : Fin 4) := (x.val i).val + M
  let s (x : Zeroes) := ∑ i, u x i ^ 2
  have div (x) : M ∣ s x := by
    rw [← ZMod.natCast_eq_zero_iff]
    simp [s,u,x.property]
  have bd (x) : s x ≤ 16*M^2 := by
    calc
      _ ≤ ∑ _i : Fin 4, (2*M)^2 := Finset.sum_le_sum fun i _ =>
        Nat.pow_le_pow_left (by unfold u; have := (x.val i).val_lt; omega) _
      _ = _ := by simp; ring
  let q (x : Zeroes) : Fin (16*M+1) :=
    ⟨s x / M, Nat.lt_succ_of_le ((Nat.div_le_iff_le_mul hm).mpr
      (by rw [show 16*M*M = 16*M^2 by ring]; have hb := bd x; omega))⟩
  have big : Fintype.card (Fin (16*M+1)) * (C*(16*M^2+1)*24) < Fintype.card (Zeroes) := by
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card]
    refine lt_of_le_of_lt ?_ hM
    have d : 16*M+1 ≤ 17*M := by omega
    have e : 16*M^2+1 ≤ 17*M^2 := by nlinarith
    calc
      _ ≤ 17*M * (C*(17*M^2)*24) := by gcongr
      _ ≤ _ := by nlinarith [Nat.zero_le (C*M^3)]
  obtain ⟨y,hy⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card q big
  let A := (Finset.univ.filter fun x => q x = y)
  have eq (x : ↥A) : s x.val = M*y.val := by
    have e : q x.val = y := (Finset.mem_filter.mp x.property).2
    rw [← e]
    exact (Nat.mul_div_cancel' (div _)).symm
  have inj : Function.Injective (fun x : ↥A => u x.val) := by
    intro x z hx
    apply Subtype.ext
    apply Subtype.ext
    funext i
    apply ZMod.val_injective M
    exact Nat.add_right_cancel (congrFun hx i)
  have ub := sorting (M*y.val) (fun x : ↥A => u x.val) inj
    (fun _ _ => by unfold u; omega) eq
  rw [Fintype.card_coe] at ub
  have large := lt_of_lt_of_le hy ub
  have small : M*y.val ≤ 16*M^2 := by nlinarith [y.isLt]
  refine ⟨M*y.val, lt_of_le_of_lt (Nat.mul_le_mul_left C (Nat.add_le_add_right small 1)) ?_⟩
  exact Nat.lt_of_mul_lt_mul_right large

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a025416.main := by
  rintro h ⟨K,hK⟩ N
  by_contra! no
  let L := max K N
  have attain (i) (hi : L ≤ i) := hK i ((le_max_left K N).trans hi)
  have grows (i) (hi : L ≤ i) : i ≤ a i + L := by
    induction i, hi using Nat.le_induction with
    | base => omega
    | succ i hi ih =>
      have e := no i ((le_max_right K N).trans hi) (attain i hi) (attain _ (by omega))
      have neq : a i ≠ a (i+1) := by
        intro same
        have left : r (a i) = i := Nat.sInf_mem (attain i hi)
        have right : r (a (i+1)) = i+1 := Nat.sInf_mem (attain _ (by omega))
        rw [same,right] at left
        omega
      omega
  obtain ⟨m,hm⟩ := spikes h (L+1)
  have hi : L+m < r m := by nlinarith
  have b : a (r m) ≤ m := Nat.sInf_le (show m ∈ {x | r x = r m} from rfl)
  have := grows (r m) (by omega)
  omega

end OMA.R_oeis_a025416_R1
