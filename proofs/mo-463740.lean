import OMAStatements.S_mo_463740
import Mathlib.Tactic.Group

open OMA.S_mo_463740

namespace OMA.P_mo_463740

variable {X : ℕ → Type} {G : Type} [Group G]
variable {d : ∀ {n : ℕ}, Fin (n + 2) → X (n + 1) → X n}

theorem bar_delta : IsDeltaSet (X := fun n => Fin n → G) (@barFace G _) := by
  intro n i j hij g
  funext k
  simp only [barFace]
  split_ifs <;> first | omega | grind [Fin.ext_iff, mul_assoc]

theorem spine_map (hd : IsDeltaSet d) (c : X 1 → G) (hc : IsOneCocycle d c) :
    IsDeltaMap (Y := fun n => Fin n → G) d barFace (fun _ x k => c (spineEdge d x k)) := by
  intro n
  induction n with
  | zero => intro i x; funext k; exact k.elim0
  | succ n ih =>
    intro i x
    funext k
    cases n with
    | zero =>
      rw [Subsingleton.elim (α := Fin 1) k 0]
      match i with
      | 0 => rfl
      | 1 => exact (hc x).symm
      | 2 => rfl
    | succ n =>
      have ih' (j y l) : c (spineEdge d (d j y) l) = barFace j (fun t => c (spineEdge d y t)) l :=
        congrFun (ih j y) l
      have := i.isLt
      cases k using Fin.cases with
      | zero =>
        by_cases h0 : i = 0
        · subst h0; rfl
        by_cases hm : (i : ℕ) = n + 3
        · obtain rfl : i = Fin.last _ := Fin.ext hm
          simp [barFace]
          rfl
        have h : d ⟨i, _⟩ (d (Fin.last _) x) = d (Fin.last _) (d i x) :=
          hd (n + 1) ⟨i, by omega⟩ (Fin.last _) (show (i : ℕ) < n + 3 by omega) x
        change c (spineEdge d (d (Fin.last _) (d i x)) 0) = _
        rw [← h, ih']
        by_cases h1 : (i : ℕ) = 1
        · have hz : d 0 (d (Fin.last _) x) = d (Fin.last _) (d 0 x) :=
            hd (n + 1) 0 (Fin.last _) (Nat.succ_pos _) x
          simp [barFace, h1]
          show _ * c (spineEdge d (d 0 (d (Fin.last _) x)) 0) =
            _ * c (spineEdge d (d (Fin.last _) (d 0 x)) 0)
          rw [hz]
          rfl
        · have : 1 < (i : ℕ) := by have : (i : ℕ) ≠ 0 := Fin.val_ne_of_ne h0; omega
          simp [barFace, this]
          rfl
      | succ k =>
        by_cases h0 : i = 0
        · subst h0; simp [barFace, spineEdge]
        have h : d 0 (d i x) = d ⟨i - 1, by omega⟩ (d 0 x) :=
          hd (n + 1) 0 i (Nat.pos_of_ne_zero (Fin.val_ne_of_ne h0)) x
        change c (spineEdge d (d 0 (d i x)) k) = _
        rw [h, ih']
        have : (i : ℕ) ≠ 0 := Fin.val_ne_of_ne h0
        simp only [barFace, Fin.val_succ]
        split_ifs <;> (try omega) <;> simp [spineEdge] <;> congr <;> omega

theorem map_eval {f : ∀ n, X n → Fin n → G} (hf : IsDeltaMap d barFace f)
    (n : ℕ) (x : X n) (k : Fin n) : f n x k = f 1 (spineEdge d x k) 0 := by
  induction n with
  | zero => exact k.elim0
  | succ n ih =>
    cases n with
    | zero => rw [Subsingleton.elim (α := Fin 1) k 0]; rfl
    | succ n =>
      cases k using Fin.cases with
      | zero =>
        change _ = f 1 (spineEdge d (d (Fin.last _) x) 0) 0
        rw [← ih, hf]
        simp [barFace]
      | succ k =>
        change _ = f 1 (spineEdge d (d 0 x) k) 0
        rw [← ih, hf]
        simp [barFace]
        rfl

theorem map_cocycle {f : ∀ n, X n → Fin n → G} (hf : IsDeltaMap d barFace f) :
    IsOneCocycle d (fun e => f 1 e 0) := fun x =>
  (congrArg₂ (· * ·) (congrFun (hf 1 2 x) 0) (congrFun (hf 1 0 x) 0)).trans
    (congrFun (hf 1 1 x) 0).symm

def front (d : ∀ {n : ℕ}, Fin (n + 2) → X (n + 1) → X n) : ∀ {n}, X n → X 0
  | 0, x => x
  | n + 1, x => front d (d (Fin.last _) x)

theorem front_keep (hd : IsDeltaSet d) (n : ℕ) (i : Fin (n + 2))
    (hi : (i : ℕ) ≠ 0) (x : X (n + 1)) : front d (d i x) = front d x := by
  have := i.isLt
  induction n with
  | zero =>
    obtain rfl : i = 1 := Fin.ext (show (i : ℕ) = 1 by omega)
    rfl
  | succ n ih =>
    by_cases h : (i : ℕ) = n + 2
    · obtain rfl : i = Fin.last _ := Fin.ext h
      rfl
    · have e : d ⟨i, _⟩ (d (Fin.last _) x) = d (Fin.last _) (d i x) :=
        hd n ⟨i, by omega⟩ (Fin.last _) (show (i : ℕ) < n + 2 by omega) x
      simp only [front]
      rw [← e]
      exact ih ⟨i, by omega⟩ hi _ (show (i : ℕ) < n + 2 by omega)

theorem front_edge (hd : IsDeltaSet d) (n : ℕ) (x : X (n + 1)) :
    d 1 (spineEdge d x 0) = front d x ∧ d 0 (spineEdge d x 0) = front d (d 0 x) := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    have e : d 0 (d (Fin.last _) x) = d (Fin.last _) (d 0 x) :=
      hd n 0 (Fin.last _) (Nat.succ_pos _) x
    change _ = front d (d (Fin.last _) x) ∧ _ = front d (d (Fin.last _) (d 0 x))
    rw [← e]
    exact ih _

theorem bundle_delta (hd : IsDeltaSet d) (c : X 1 → G) (hc : IsOneCocycle d c) :
    IsDeltaSet (X := fun n => X n × G) (pullbackFace d c) := by
  intro n i j hij ⟨x, a⟩
  have hbase := hd n i j hij x
  have hj : (j : ℕ) ≠ 0 := by omega
  by_cases hi : (i : ℕ) = 0
  · obtain rfl : i = 0 := Fin.ext hi
    have h := congrFun (spine_map hd c hc (n + 1) j x) 0
    simp [barFace] at h
    split_ifs at h
    · have : (j : ℕ) - 1 ≠ 0 := by omega
      simp [pullbackFace, hj, this, hbase, h]
    · have : (j : ℕ) - 1 = 0 := by omega
      simp [pullbackFace, hj, this, hbase, h, mul_assoc]
      rfl
    · omega
  · have : (j : ℕ) - 1 ≠ 0 := by omega
    simp [pullbackFace, hi, hj, this, hbase]

theorem gauge_map (hd : IsDeltaSet d) {c₁ c₂ : X 1 → G} (a : X 0 → G)
    (ha : ∀ e : X 1, c₁ e * a (d 0 e) = a (d 1 e) * c₂ e) :
    IsDeltaMap (X := fun n => X n × G) (Y := fun n => X n × G)
      (pullbackFace d c₁) (pullbackFace d c₂) (fun _ p => (p.1, p.2 * a (front d p.1))) := by
  intro n i ⟨x, g⟩
  by_cases hi : (i : ℕ) = 0
  · obtain rfl : i = 0 := Fin.ext hi
    have h := ha (spineEdge d x 0)
    rw [(front_edge hd n x).1, (front_edge hd n x).2] at h
    simp [pullbackFace, mul_assoc, h]
  · simp [pullbackFace, hi, front_keep hd n i hi x]

theorem gauge_iso (hd : IsDeltaSet d) (c₁ c₂ : X 1 → G) :
    AreCohomologous d c₁ c₂ ↔ ∃ F, IsPrincipalBundleIso d c₁ c₂ F := by
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨fun _ p => (p.1, p.2 * a (front d p.1)), gauge_map hd a (by simp [ha, mul_assoc]), ?_, ?_,
      fun _ p => (p.1, p.2 * (a (front d p.1))⁻¹), gauge_map hd (fun v => (a v)⁻¹) (by simp [ha, mul_assoc]),
      ?_, ?_, ?_, ?_⟩ <;> intros <;> simp [mul_assoc]
  · rintro ⟨F, hm, hb, he, _⟩
    refine ⟨fun v => (F 0 (v, 1)).2, fun e => ?_⟩
    have h0 := congrArg Prod.snd (hm 0 0 (e, 1))
    have h1 : (F 0 (d 1 e, 1)).2 = (F 1 (e, 1)).2 := congrArg Prod.snd (hm 0 1 (e, 1))
    simp only [pullbackFace, Fin.val_zero, if_true, spineEdge, hb] at h0
    rw [one_mul, ← mul_one (c₁ e), he, ← h1] at h0
    exact (eq_inv_mul_of_mul_eq h0.symm).trans (mul_assoc _ _ _).symm

theorem gauge_cocycle (hd : IsDeltaSet d) {c₁ c₂ : X 1 → G}
    (hc : IsOneCocycle d c₁) (hg : AreCohomologous d c₁ c₂) : IsOneCocycle d c₂ := by
  obtain ⟨a, ha : ∀ e, c₂ e = (a (d 1 e))⁻¹ * c₁ e * a (d 0 e)⟩ := hg
  intro x
  have hx : c₁ (d 2 x) * c₁ (d 0 x) = c₁ (d 1 x) := hc x
  change c₂ (d 2 x) * c₂ (d 0 x) = c₂ (d 1 x)
  have h01 : d 0 (d 1 x) = d 0 (d 0 x) := hd 0 0 1 Nat.one_pos x
  have h02 : d 0 (d 2 x) = d 1 (d 0 x) := hd 0 0 2 Nat.two_pos x
  have h12 : d 1 (d 2 x) = d 1 (d 1 x) := hd 0 1 2 Nat.one_lt_two x
  simp [ha, h01, h02, h12, ← hx, mul_assoc]

end OMA.P_mo_463740

open OMA.P_mo_463740

theorem OMA.solution : type_of% @OMA.S_mo_463740.main := by
  intro X G _ d hd
  refine ⟨bar_delta, fun c => ⟨fun hc => ⟨_, spine_map hd c hc, fun _ => rfl⟩, ?_⟩, ?_,
    bundle_delta hd, fun c₁ c₂ _ _ => gauge_iso hd c₁ c₂, fun _ _ => gauge_cocycle hd, ?_⟩
  · rintro ⟨f, hf, h⟩
    obtain rfl := funext h
    exact map_cocycle hf
  · intro f₁ f₂ h₁ h₂ he n x
    funext k
    rw [map_eval h₁, map_eval h₂]
    apply he
  · intro v hv c₁ c₂ _ _
    rw [← gauge_iso hd c₁ c₂]
    refine ⟨fun ⟨a, ha⟩ => ⟨a v, fun e => ?_⟩, fun ⟨g, hg⟩ => ⟨fun _ => g, hg⟩⟩
    rw [ha]
    congr <;> apply hv
