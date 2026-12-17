import OMAStatements.S_mo_483060

open OMA.S_mo_483060

namespace OMANil

variable {F : Type} [Field F]

noncomputable def rk {V : Type} [AddCommGroup V] [Module F V] (N : Module.End F V) (k : ℕ) : ℕ :=
  Module.finrank F (LinearMap.range (N ^ k))

def Sim {V W : Type} [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    (N : Module.End F V) (M : Module.End F W) : Prop :=
  ∃ e : V ≃ₗ[F] W, ∀ x, e (N x) = M (e x)

lemma sim_pow {V W : Type} [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    {N : Module.End F V} {M : Module.End F W} (e : V ≃ₗ[F] W) (he : ∀ x, e (N x) = M (e x))
    (k : ℕ) (x : V) : e ((N ^ k) x) = (M ^ k) (e x) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Module.End.mul_apply, pow_succ, Module.End.mul_apply, ← he, ih]

lemma sim_refl {V : Type} [AddCommGroup V] [Module F V] (N : Module.End F V) : Sim N N :=
  ⟨LinearEquiv.refl F V, fun _ => rfl⟩

lemma sim_symm {V W : Type} [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    {N : Module.End F V} {M : Module.End F W} (h : Sim N M) : Sim M N := by
  obtain ⟨e, he⟩ := h
  refine ⟨e.symm, fun y => ?_⟩
  apply e.injective
  rw [he, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

lemma sim_trans {V W U : Type} [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    [AddCommGroup U] [Module F U]
    {N : Module.End F V} {M : Module.End F W} {L : Module.End F U} (h : Sim N M) (h2 : Sim M L) :
    Sim N L := by
  obtain ⟨e, he⟩ := h
  obtain ⟨e2, he2⟩ := h2
  exact ⟨e.trans e2, fun x => by simp [he, he2]⟩

lemma sim_rk {V W : Type} [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    {N : Module.End F V} {M : Module.End F W} (h : Sim N M) (k : ℕ) : rk N k = rk M k := by
  obtain ⟨e, he⟩ := h
  unfold rk
  have : LinearMap.range (M ^ k) = (LinearMap.range (N ^ k)).map e.toLinearMap := by
    ext y
    constructor
    · rintro ⟨z, rfl⟩
      refine ⟨(N ^ k) (e.symm z), ⟨e.symm z, rfl⟩, ?_⟩
      simp [sim_pow e he k]
    · rintro ⟨x, ⟨z, rfl⟩, rfl⟩
      exact ⟨e z, by simp [sim_pow e he k]⟩
  rw [this]
  exact (LinearEquiv.finrank_map_eq e _).symm

lemma finrank_prod_sub {A B : Type} [AddCommGroup A] [Module F A] [AddCommGroup B] [Module F B]
    [FiniteDimensional F A] [FiniteDimensional F B] (p : Submodule F A) (q : Submodule F B) :
    Module.finrank F (p.prod q) = Module.finrank F p + Module.finrank F q := by
  have hinj : Function.Injective (p.subtype.prodMap q.subtype) := by
    intro a b h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)
  have hr : LinearMap.range (p.subtype.prodMap q.subtype) = p.prod q := by
    rw [LinearMap.range_prodMap, Submodule.range_subtype, Submodule.range_subtype]
  have := (LinearEquiv.ofInjective _ hinj).finrank_eq
  rw [hr] at this
  rw [← this, Module.finrank_prod]

lemma prodMap_pow' {A B : Type} [AddCommGroup A] [Module F A] [AddCommGroup B] [Module F B]
    (S : Module.End F A) (Q : Module.End F B) (k : ℕ) :
    (S.prodMap Q) ^ k = (S ^ k).prodMap (Q ^ k) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ, pow_succ, pow_succ, ih, LinearMap.prodMap_mul]

lemma rk_prod {A B : Type} [AddCommGroup A] [Module F A] [AddCommGroup B] [Module F B]
    [FiniteDimensional F A] [FiniteDimensional F B]
    (S : Module.End F A) (Q : Module.End F B) (k : ℕ) :
    rk (S.prodMap Q) k = rk S k + rk Q k := by
  unfold rk
  rw [prodMap_pow', LinearMap.range_prodMap, finrank_prod_sub]

lemma sim_prod {A B C : Type} [AddCommGroup A] [Module F A] [AddCommGroup B] [Module F B]
    [AddCommGroup C] [Module F C]
    (S : Module.End F A) {Q : Module.End F B} {Q' : Module.End F C} (h : Sim Q Q') :
    Sim (S.prodMap Q) (S.prodMap Q') := by
  obtain ⟨e, he⟩ := h
  exact ⟨LinearEquiv.prodCongr (LinearEquiv.refl F A) e, fun x => by simp [he]⟩


def shift (m : ℕ) : Module.End F (Fin (m + 1) → F) where
  toFun c := fun j => Fin.cases (motive := fun _ => F) 0 (fun i => c i.castSucc) j
  map_add' a b := by
    ext j
    refine Fin.cases ?_ ?_ j <;> simp
  map_smul' r a := by
    ext j
    refine Fin.cases ?_ ?_ j <;> simp

lemma shift_zero (m : ℕ) (c : Fin (m + 1) → F) : shift m c 0 = 0 := by
  simp [shift]

lemma shift_succ (m : ℕ) (c : Fin (m + 1) → F) (i : Fin m) :
    shift m c i.succ = c i.castSucc := by
  simp [shift]

variable {V : Type} [AddCommGroup V] [Module F V]

noncomputable def chain (N : Module.End F V) (v : V) (m : ℕ) : (Fin (m + 1) → F) →ₗ[F] V :=
  Fintype.linearCombination F (fun i : Fin (m + 1) => (N ^ (i : ℕ)) v)

lemma chain_apply (N : Module.End F V) (v : V) (m : ℕ) (c : Fin (m + 1) → F) :
    chain N v m c = ∑ i : Fin (m + 1), c i • (N ^ (i : ℕ)) v := by
  simp [chain, Fintype.linearCombination_apply]

lemma chain_shift (N : Module.End F V) (v : V) (m : ℕ) (hN : N ^ (m + 1) = 0)
    (c : Fin (m + 1) → F) : N (chain N v m c) = chain N v m (shift m c) := by
  rw [chain_apply, chain_apply, map_sum, Fin.sum_univ_castSucc, Fin.sum_univ_succ]
  simp only [map_smul, shift_zero, zero_smul, zero_add, shift_succ, Fin.val_succ,
    Fin.val_castSucc, Fin.val_last]
  have h1 : N ((N ^ m) v) = 0 := by
    rw [← Module.End.mul_apply, ← pow_succ' N m, hN]; rfl
  rw [h1, smul_zero, add_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Module.End.mul_apply, ← pow_succ' N (i : ℕ)]

noncomputable def phiMap (N : Module.End F V) (φ : Module.Dual F V) (m : ℕ) :
    V →ₗ[F] (Fin (m + 1) → F) :=
  LinearMap.pi (fun j : Fin (m + 1) => φ ∘ₗ (N ^ (j : ℕ)))

lemma phiMap_apply (N : Module.End F V) (φ : Module.Dual F V) (m : ℕ) (x : V) (j : Fin (m + 1)) :
    phiMap N φ m x j = φ ((N ^ (j : ℕ)) x) := rfl

lemma chain_inj_aux (N : Module.End F V) (v : V) (m : ℕ) (hN : N ^ (m + 1) = 0)
    (φ : Module.Dual F V) (hφ : φ ((N ^ m) v) = 1) (c : Fin (m + 1) → F) (x : V)
    (hx : x ∈ LinearMap.ker (phiMap N φ m)) (h : chain N v m c + x = 0) : c = 0 := by
  have key : ∀ i : ℕ, ∀ hi : i < m + 1, c ⟨i, hi⟩ = 0 := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
    intro hi
    have hx0 : φ ((N ^ (m - i)) x) = 0 := by
      have := congrFun (LinearMap.mem_ker.mp hx) ⟨m - i, by omega⟩
      simpa [phiMap_apply] using this
    have hneg : chain N v m c = -x := eq_neg_of_add_eq_zero_left h
    have h2 : φ ((N ^ (m - i)) (chain N v m c)) = 0 := by
      rw [hneg, map_neg, map_neg, hx0, neg_zero]
    rw [chain_apply, map_sum, map_sum] at h2
    simp only [map_smul, smul_eq_mul] at h2
    rw [Finset.sum_eq_single (⟨i, hi⟩ : Fin (m + 1))] at h2
    · have : (N ^ (m - i)) ((N ^ ((⟨i, hi⟩ : Fin (m + 1)) : ℕ)) v) = (N ^ m) v := by
        rw [← Module.End.mul_apply, ← pow_add]
        congr 2
        simp only
        omega
      rw [this, hφ, mul_one] at h2
      exact h2
    · intro j _ hj
      rcases lt_or_gt_of_ne (fun h' : (j : ℕ) = i => hj (Fin.ext h')) with hlt | hgt
      · rw [ih j hlt j.isLt] at *
        simp
      · have : (N ^ (m - i)) ((N ^ (j : ℕ)) v) = 0 := by
          rw [← Module.End.mul_apply, ← pow_add]
          have : N ^ (m - i + (j : ℕ)) = N ^ (m + 1) * N ^ (m - i + (j : ℕ) - (m + 1)) := by
            rw [← pow_add]
            congr 1
            omega
          rw [this, hN]
          simp
        rw [this, map_zero, mul_zero]
    · intro h'
      exact absurd (Finset.mem_univ _) h'
  funext j
  exact key j j.isLt

lemma finrank_ker_phiMap [FiniteDimensional F V] (N : Module.End F V) (φ : Module.Dual F V)
    (m : ℕ) : Module.finrank F V ≤ Module.finrank F (LinearMap.ker (phiMap N φ m)) + (m + 1) := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (phiMap N φ m)
  have h2 : Module.finrank F (LinearMap.range (phiMap N φ m)) ≤ m + 1 := by
    have := Submodule.finrank_le (LinearMap.range (phiMap N φ m))
    simpa using this
  omega

lemma decomp [FiniteDimensional F V] (N : Module.End F V) (m : ℕ) (hN : N ^ (m + 1) = 0) (v : V)
    (hv : (N ^ m) v ≠ 0) :
    ∃ (C : Submodule F V) (hC : ∀ x ∈ C, N x ∈ C),
      Sim ((shift m).prodMap (N.restrict hC)) N ∧
        Module.finrank F C + (m + 1) = Module.finrank F V := by
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one F hv
  have hC : ∀ x ∈ LinearMap.ker (phiMap N φ m), N x ∈ LinearMap.ker (phiMap N φ m) := by
    intro x hx
    rw [LinearMap.mem_ker]
    funext j
    rw [phiMap_apply]
    have hx' := fun j : Fin (m + 1) => congrFun (LinearMap.mem_ker.mp hx) j
    simp only [phiMap_apply] at hx'
    simp only [Pi.zero_apply]
    rw [← Module.End.mul_apply, ← pow_succ]
    by_cases hj : (j : ℕ) + 1 < m + 1
    · exact hx' ⟨(j : ℕ) + 1, hj⟩
    · have : N ^ ((j : ℕ) + 1) = 0 := by
        have hjm : (j : ℕ) + 1 = m + 1 := by omega
        rw [hjm, hN]
      rw [this]
      simp
  refine ⟨LinearMap.ker (phiMap N φ m), hC, ?_⟩
  let f : ((Fin (m + 1) → F) × LinearMap.ker (phiMap N φ m)) →ₗ[F] V :=
    (chain N v m).coprod (LinearMap.ker (phiMap N φ m)).subtype
  have hf : ∀ p, f p = chain N v m p.1 + (p.2 : V) := fun p => rfl
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨c, x⟩ h
    rw [hf] at h
    have hc := chain_inj_aux N v m hN φ hφ c x x.2 h
    subst hc
    rw [map_zero, zero_add] at h
    exact Prod.ext rfl (Subtype.ext h)
  have hd : Module.finrank F V ≤ Module.finrank F (LinearMap.ker (phiMap N φ m)) + (m + 1) :=
    finrank_ker_phiMap N φ m
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_prod, Module.finrank_fin_fun] at hle
  have hsurj : Function.Surjective f :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
      rw [Module.finrank_prod, Module.finrank_fin_fun]; omega)).mp hinj
  refine ⟨?_, by omega⟩
  refine ⟨LinearEquiv.ofBijective f ⟨hinj, hsurj⟩, fun p => ?_⟩
  obtain ⟨c, x⟩ := p
  change f (shift m c, N.restrict hC x) = N (f (c, x))
  rw [hf, hf]
  simp only [LinearMap.coe_restrict_apply]
  rw [map_add, chain_shift N v m hN c]

lemma rk_zero {X : Type} [AddCommGroup X] [Module F X] (N : Module.End F X) :
    rk N 0 = Module.finrank F X := by
  unfold rk
  rw [pow_zero, Module.End.one_eq_id, LinearMap.range_id, finrank_top]

lemma restrict_pow_apply {X : Type} [AddCommGroup X] [Module F X] (N : Module.End F X)
    (C : Submodule F X) (hC : ∀ x ∈ C, N x ∈ C) (k : ℕ) (x : C) :
    (((N.restrict hC) ^ k) x : X) = (N ^ k) x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Module.End.mul_apply, pow_succ, Module.End.mul_apply, ih]
    rfl

lemma pow_eq_zero_of_rk {X : Type} [AddCommGroup X] [Module F X] [FiniteDimensional F X]
    (N : Module.End F X) (k : ℕ) (h : rk N k = 0) : N ^ k = 0 := by
  unfold rk at h
  rw [Submodule.finrank_eq_zero] at h
  exact LinearMap.range_eq_bot.mp h

lemma rk_pos_of_ne {X : Type} [AddCommGroup X] [Module F X] [FiniteDimensional F X]
    (N : Module.End F X) (k : ℕ) (h : N ^ k ≠ 0) : rk N k ≠ 0 := fun h0 =>
  h (pow_eq_zero_of_rk N k h0)

lemma key : ∀ (d : ℕ) (X Y : Type) [AddCommGroup X] [Module F X] [FiniteDimensional F X]
    [AddCommGroup Y] [Module F Y] [FiniteDimensional F Y] (N : Module.End F X)
    (M : Module.End F Y), Module.finrank F X = d → (∃ m, N ^ m = 0) →
    (∀ k, rk N k = rk M k) → Sim N M := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro X Y _ _ _ _ _ _ N M hd hnil hrk
  by_cases hX : Subsingleton X
  · have h0 : Module.finrank F X = 0 := Module.finrank_zero_of_subsingleton
    have h1 : Module.finrank F Y = Module.finrank F X := by
      rw [← rk_zero N, ← rk_zero M, hrk 0]
    have hY : Subsingleton Y := (Module.finrank_zero_iff (R := F)).mp (by omega)
    exact ⟨LinearEquiv.ofFinrankEq X Y h1.symm, fun x => Subsingleton.elim _ _⟩
  · have hXn : Nontrivial X := not_subsingleton_iff_nontrivial.mp hX
    classical
    let p := Nat.find hnil
    have hp : N ^ p = 0 := Nat.find_spec hnil
    have hp0 : p ≠ 0 := by
      intro h0
      rw [h0, pow_zero] at hp
      exact one_ne_zero hp
    obtain ⟨m, hm⟩ : ∃ m, p = m + 1 := ⟨p - 1, by omega⟩
    rw [hm] at hp
    have hpm : N ^ m ≠ 0 := Nat.find_min hnil (by omega)
    obtain ⟨v, hv⟩ : ∃ v, (N ^ m) v ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hpm (LinearMap.ext hcon)
    have hMp : M ^ (m + 1) = 0 := by
      apply pow_eq_zero_of_rk
      rw [← hrk]
      unfold rk
      rw [hp]
      simp
    have hMm : M ^ m ≠ 0 := by
      intro h0
      apply rk_pos_of_ne N m hpm
      rw [hrk]
      unfold rk
      rw [h0]
      simp
    obtain ⟨w, hw⟩ : ∃ w, (M ^ m) w ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hMm (LinearMap.ext hcon)
    obtain ⟨C, hC, hS, hdC⟩ := decomp N m hp v hv
    obtain ⟨C', hC', hS', hdC'⟩ := decomp M m hMp w hw
    have hr : ∀ k, rk (N.restrict hC) k = rk (M.restrict hC') k := by
      intro k
      have e1 := sim_rk hS k
      have e2 := sim_rk hS' k
      rw [rk_prod] at e1 e2
      have := hrk k
      omega
    have hnil' : ∃ j, (N.restrict hC) ^ j = 0 := by
      refine ⟨m + 1, LinearMap.ext fun x => Subtype.ext ?_⟩
      rw [restrict_pow_apply, hp]
      rfl
    have hlt : Module.finrank F C < d := by omega
    have hIH := ih _ hlt C C' (N.restrict hC) (M.restrict hC') rfl hnil' hr
    exact sim_trans (sim_symm hS) (sim_trans (sim_prod (shift m) hIH) hS')

lemma toLin_pow {n : ℕ} (A : Matrix (Fin n) (Fin n) F) (k : ℕ) :
    (Matrix.toLin' A) ^ k = Matrix.toLin' (A ^ k) := by
  induction k with
  | zero => rw [pow_zero, pow_zero, Matrix.toLin'_one, Module.End.one_eq_id]
  | succ k ih => rw [pow_succ, ih, pow_succ, Matrix.toLin'_mul]; rfl

lemma rk_toLin {n : ℕ} (A : Matrix (Fin n) (Fin n) F) (k : ℕ) :
    rk (Matrix.toLin' A) k = (A ^ k).rank := by
  unfold rk Matrix.rank
  rw [toLin_pow]
  rfl

lemma sim_of_conj {n : ℕ} (A B : Matrix (Fin n) (Fin n) F)
    (P : (Matrix (Fin n) (Fin n) F)ˣ)
    (h : (P : Matrix (Fin n) (Fin n) F) * A * ((P⁻¹ : (Matrix (Fin n) (Fin n) F)ˣ) :
          Matrix (Fin n) (Fin n) F) = B) : Sim (Matrix.toLin' A) (Matrix.toLin' B) := by
  have h1 : (P : Matrix (Fin n) (Fin n) F) * A = B * P := by
    rw [← h, Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]
  let e : (Fin n → F) ≃ₗ[F] (Fin n → F) :=
    LinearEquiv.ofLinearMap (Matrix.toLin' (P : Matrix (Fin n) (Fin n) F))
      (Matrix.toLin' ((P⁻¹ : (Matrix (Fin n) (Fin n) F)ˣ) : Matrix (Fin n) (Fin n) F))
      (by rw [← Matrix.toLin'_mul, Units.mul_inv, Matrix.toLin'_one])
      (by rw [← Matrix.toLin'_mul, Units.inv_mul, Matrix.toLin'_one])
  refine ⟨e, fun x => ?_⟩
  change (Matrix.toLin' (P : Matrix (Fin n) (Fin n) F)) (Matrix.toLin' A x) =
    Matrix.toLin' B (Matrix.toLin' (P : Matrix (Fin n) (Fin n) F) x)
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← Matrix.toLin'_mul, ← Matrix.toLin'_mul, h1]

lemma conj_of_sim {n : ℕ} (A B : Matrix (Fin n) (Fin n) F)
    (h : Sim (Matrix.toLin' A) (Matrix.toLin' B)) :
    ∃ P : (Matrix (Fin n) (Fin n) F)ˣ,
        (P : Matrix (Fin n) (Fin n) F) * A * ((P⁻¹ : (Matrix (Fin n) (Fin n) F)ˣ) :
          Matrix (Fin n) (Fin n) F) = B := by
  obtain ⟨e, he⟩ := h
  let Pm : Matrix (Fin n) (Fin n) F := LinearMap.toMatrix' e.toLinearMap
  let Qm : Matrix (Fin n) (Fin n) F := LinearMap.toMatrix' e.symm.toLinearMap
  have hPQ : Pm * Qm = 1 := by
    rw [← LinearMap.toMatrix'_comp]
    have : e.toLinearMap ∘ₗ e.symm.toLinearMap = LinearMap.id := by
      ext x; simp
    rw [this, LinearMap.toMatrix'_id]
  have hQP : Qm * Pm = 1 := by
    rw [← LinearMap.toMatrix'_comp]
    have : e.symm.toLinearMap ∘ₗ e.toLinearMap = LinearMap.id := by
      ext x; simp
    rw [this, LinearMap.toMatrix'_id]
  refine ⟨⟨Pm, Qm, hPQ, hQP⟩, ?_⟩
  change Pm * A * Qm = B
  have h1 : Pm * A = B * Pm := by
    have hP : Matrix.toLin' Pm = e.toLinearMap := Matrix.toLin'_toMatrix' _
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_mul, hP]
    exact LinearMap.ext fun x => he x
  rw [h1, Matrix.mul_assoc, hPQ, Matrix.mul_one]

lemma solution_aux (n : ℕ) (A B : Matrix (Fin n) (Fin n) F) (hA : IsNilpotent A) :
    ((∃ P : (Matrix (Fin n) (Fin n) F)ˣ,
        (P : Matrix (Fin n) (Fin n) F) * A * ((P⁻¹ : (Matrix (Fin n) (Fin n) F)ˣ) :
          Matrix (Fin n) (Fin n) F) = B) ↔
      ∀ k : ℕ, (A ^ k).rank = (B ^ k).rank) := by
  constructor
  · rintro ⟨P, hP⟩ k
    rw [← rk_toLin, ← rk_toLin]
    exact sim_rk (sim_of_conj A B P hP) k
  · intro h
    apply conj_of_sim
    obtain ⟨K, hK⟩ := hA
    refine key _ _ _ (Matrix.toLin' A) (Matrix.toLin' B) rfl ⟨K, ?_⟩ ?_
    · rw [toLin_pow, hK, map_zero]
    · intro k
      rw [rk_toLin, rk_toLin]
      exact h k
end OMANil

theorem OMA.solution : type_of% @OMA.S_mo_483060.main := by
  intro F _ n A B hA
  exact OMANil.solution_aux n A B hA
