import OMAStatements.S_mo_495418
import Mathlib

-- Problem: mo-495418
-- Upstream: https://mathoverflow.net/questions/495418
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_495418
open OMA.S_mo_495418

lemma dotLin {r : ℕ} (a u v : Fin r → ℤ) (c d : ℤ) :
    intDot a (fun i => c * u i + d * v i) = c * intDot a u + d * intDot a v := by
  induction r with
  | zero => simp [intDot]
  | succ r ih =>
    simp only [intDot]
    rw [ih _ (fun i => u i.castSucc) (fun i => v i.castSucc)]
    ring

lemma bound {m : ℕ} (f : Fin m → ℕ) (C : ℕ) :
    finMaxNat f ≤ C ↔ ∀ i, f i ≤ C := by
  induction m with
  | zero => simp [finMaxNat]
  | succ m ih =>
    rw [finMaxNat, max_le_iff, ih]
    exact ⟨fun h i => Fin.lastCases h.2 h.1 i, fun h => ⟨fun i => h _, h _⟩⟩

lemma scale {m : ℕ} (f : Fin m → ℕ) (c : ℕ) :
    finMaxNat (fun i => c * f i) = c * finMaxNat f := by
  induction m with
  | zero => simp [finMaxNat]
  | succ m ih =>
    rw [finMaxNat, finMaxNat, ih (fun i => f i.castSucc), Nat.mul_max_mul_left]

lemma iso (u v : ℤ × ℤ × ℤ) : Qindef (hypIso u) (hypIso v) = Qindef u v := by
  unfold Qindef hypIso
  dsimp
  ring

lemma impossible {α : Type} [Finite α] (f : ℕ → α) (h : Function.Injective f) : False :=
  by have := Finite.of_injective f h; exact not_finite ℕ

lemma kernel (G : Type) (grp : Grp G) (p : ℤ × ℤ → G) (g : G)
    (hp : ∀ a b c d : ℤ, p (a+c,b+d) = grp.mul (p (a,b)) (p (c,d)))
    (hr : ∀ x, ∃ k, p x = gPow grp g k)
    (hi : ∀ k l, gPow grp g k = gPow grp g l → k = l) :
    ∃ w, w ≠ (0,0) ∧ p w = grp.one := by
  let : Mul G := ⟨grp.mul⟩
  let : Inv G := ⟨grp.inv⟩
  let : One G := ⟨grp.one⟩
  let : Group G := Group.ofLeftAxioms grp.mul_assoc grp.one_mul grp.mul_left_inv
  have hn (n : ℕ) : gPowNat grp g n = g ^ n := by
    induction n with
    | zero => rw [gPowNat, pow_zero]; rfl
    | succ n ih => rw [gPowNat, ih, pow_succ]; rfl
  have hz (z : ℤ) : gPow grp g z = g ^ z := by
    cases z with
    | ofNat n => exact (hn n).trans (zpow_natCast g n).symm
    | negSucc n => rw [gPow, hn, zpow_negSucc]; rfl
  choose e he using hr
  have add (x y : ℤ × ℤ) : e (x+y) = e x + e y := by
    apply hi
    rw [← he, hz, zpow_add, ← hz, ← hz, ← he, ← he]
    exact hp x.1 x.2 y.1 y.2
  let E : ℤ × ℤ →+ ℤ := { toFun := e, map_add' := add, map_zero' := by
                            have h := add 0 0
                            simp at h
                            exact h }
  suffices ∃ w, w ≠ (0,0) ∧ E w = 0 by
    obtain ⟨w, hw, hw'⟩ := this
    change e w = 0 at hw'
    exact ⟨w, hw, (he w).trans (by rw [hw']; rfl)⟩
  by_cases h : E (1,0) = 0
  · exact ⟨(1,0), by simp, h⟩
  refine ⟨E (0,1) • ((1,0) : ℤ × ℤ) - E (1,0) • ((0,1) : ℤ × ℤ), ?_, ?_⟩
  · intro hw
    apply h
    simpa using congrArg Prod.snd hw
  · rw [map_sub, map_zsmul, map_zsmul, zsmul_eq_mul, zsmul_eq_mul, mul_comm]
    simp

end OMA.Aux_mo_495418
open OMA.S_mo_495418 OMA.Aux_mo_495418

theorem OMA.solution : type_of% @OMA.S_mo_495418.main := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, iso, ?_⟩, ?_, kernel⟩
  · intro m r L c v
    unfold thurstonNorm
    rw [← scale]
    congr 1
    funext i
    have h := dotLin (L i) v v c 0
    simp only [zero_mul, add_zero] at h
    rw [h, Int.natAbs_mul]
  · intro m r L u v
    apply (bound _ _).mpr
    intro i
    have h := dotLin (L i) u v 1 1
    simp only [one_mul] at h
    rw [h]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add
      ((bound _ _).mp (le_refl (thurstonNorm L u)) i)
      ((bound _ _).mp (le_refl (thurstonNorm L v)) i))
  · rintro m r L C nd ⟨f, inj, hf⟩
    let F (k : ℕ) (i : Fin m) : Set.Icc (-(C : ℤ)) (C : ℤ) :=
      ⟨intDot (L i) (f k), by
        have h : (intDot (L i) (f k)).natAbs ≤ C := (bound _ _).mp (hf k) i
        exact Set.mem_Icc.mpr (by omega)⟩
    apply impossible F
    intro i j hij
    apply inj
    have hz : (fun t => 1 * f i t + (-1) * f j t) = fun _ => 0 := by
      apply nd
      apply Nat.eq_zero_of_le_zero
      apply (bound _ _).mpr
      intro t
      have he : intDot (L t) (f i) = intDot (L t) (f j) :=
        congrArg Subtype.val (congrFun hij t)
      rw [dotLin, he]
      simp
    funext t
    have ht := congrFun hz t
    omega
  · intro u v
    unfold Qindef
    ring
  · rintro ⟨x,y,z⟩
    simp only [hypIso, hypIsoInv, Prod.mk.injEq]
    omega
  · intro v hx hy hz
    constructor
    · intro k
      induction k with
      | zero => rfl
      | succ k ih => rw [iterHyp, iso, ih]
    · have hp (k : ℕ) : 0 ≤ (iterHyp k v).1 ∧ 0 ≤ (iterHyp k v).2.1 ∧
          0 < (iterHyp k v).2.2 := by
        induction k with
        | zero => exact ⟨hx, hy, hz⟩
        | succ k ih =>
          simp only [iterHyp, hypIso]
          omega
      have hm : StrictMono (fun k => (iterHyp k v).2.2) := by
        apply strictMono_nat_of_lt_succ
        intro k
        have := hp k
        simp only [iterHyp, hypIso]
        omega
      exact fun _ _ h => hm.injective (congrArg (fun w : ℤ × ℤ × ℤ => w.2.2) h)
  · rintro C ⟨f, inj, hf⟩
    let I := Set.Icc (-(C : ℤ)) (C : ℤ)
    have hb (k : ℕ) : (f k).1 ∈ I ∧ (f k).2.1 ∈ I ∧ (f k).2.2 ∈ I := by
      have h := hf k
      unfold Qpos at h
      have sq (x : ℤ) : x ≤ x*x ∧ -x ≤ x*x := by
        by_cases hx : x ≥ 1
        · constructor <;> nlinarith
        by_cases hy : x ≤ -1
        · constructor <;> nlinarith
        have : x = 0 := by omega
        simp [this]
      have a := sq (f k).1
      have b := sq (f k).2.1
      have c := sq (f k).2.2
      simp only [I, Set.mem_Icc]
      omega
    let F (k : ℕ) : I × I × I :=
      (⟨_, (hb k).1⟩, ⟨_, (hb k).2.1⟩, ⟨_, (hb k).2.2⟩)
    apply impossible F
    intro i j h
    exact inj i j (congrArg (fun w : I × I × I => (w.1.val,w.2.1.val,w.2.2.val)) h)
