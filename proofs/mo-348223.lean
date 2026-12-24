import OMAStatements.S_mo_348223
import Mathlib
-- Credit: @pankajarm

universe u

namespace OMA.S_mo_348223.Pf

def sw (i k : ℕ) : ℕ := if k = i then i + 1 else if k = i + 1 then i else k

def sigP (i : ℕ) : Equiv.Perm (ℕ × ℤ) where
  toFun x := (sw i x.1, x.2 + if x.1 = i + 1 then 1 else 0)
  invFun x := (sw i x.1, x.2 - if x.1 = i then 1 else 0)
  left_inv x := by
    obtain ⟨k, m⟩ := x
    simp only [sw]
    ext <;> simp only <;> split_ifs <;> omega
  right_inv x := by
    obtain ⟨k, m⟩ := x
    simp only [sw]
    ext <;> simp only <;> split_ifs <;> omega

def tauP (i : ℕ) : Equiv.Perm (ℕ × ℤ) where
  toFun x := (sw i x.1, x.2)
  invFun x := (sw i x.1, x.2)
  left_inv x := by
    obtain ⟨k, m⟩ := x
    simp only [sw]
    ext <;> simp only <;> split_ifs <;> omega
  right_inv x := by
    obtain ⟨k, m⟩ := x
    simp only [sw]
    ext <;> simp only <;> split_ifs <;> omega

lemma sigP_apply (i k : ℕ) (m : ℤ) : sigP i (k, m) = (sw i k, m + if k = i + 1 then 1 else 0) := rfl
lemma tauP_apply (i k : ℕ) (m : ℤ) : tauP i (k, m) = (sw i k, m) := rfl

lemma ss_far (i j : ℕ) (h : i + 1 < j ∨ j + 1 < i) : sigP i * sigP j = sigP j * sigP i := by
  ext ⟨k, m⟩ <;> simp only [Equiv.Perm.mul_apply, sigP_apply, sw] <;> split_ifs <;> omega

lemma ss_braid1 (i : ℕ) :
    sigP i * (sigP (i + 1) * sigP i) = sigP (i + 1) * (sigP i * sigP (i + 1)) := by
  ext ⟨k, m⟩ <;>
  rcases (show k = i ∨ k = i + 1 ∨ k = i + 2 ∨ (k ≠ i ∧ k ≠ i + 1 ∧ k ≠ i + 2) by omega)
    with hk | hk | hk | ⟨h1, h2, h3⟩ <;>
  simp (disch := omega) only [Equiv.Perm.mul_apply, sigP_apply, sw, if_pos, if_neg, ite_true, ite_false] <;> omega

lemma ts_braid1 (i : ℕ) :
    tauP i * (sigP (i + 1) * tauP i) = tauP (i + 1) * (sigP i * tauP (i + 1)) := by
  ext ⟨k, m⟩ <;>
  rcases (show k = i ∨ k = i + 1 ∨ k = i + 2 ∨ (k ≠ i ∧ k ≠ i + 1 ∧ k ≠ i + 2) by omega)
    with hk | hk | hk | ⟨h1, h2, h3⟩ <;>
  simp (disch := omega) only [Equiv.Perm.mul_apply, sigP_apply, tauP_apply, sw, if_pos, if_neg, ite_true, ite_false] <;> omega

lemma ts_braid2 (i : ℕ) :
    tauP (i + 1) * (sigP i * tauP (i + 1)) = tauP i * (sigP (i + 1) * tauP i) := (ts_braid1 i).symm

lemma tt_braid1 (i : ℕ) :
    tauP i * (tauP (i + 1) * tauP i) = tauP (i + 1) * (tauP i * tauP (i + 1)) := by
  ext ⟨k, m⟩ <;>
  rcases (show k = i ∨ k = i + 1 ∨ k = i + 2 ∨ (k ≠ i ∧ k ≠ i + 1 ∧ k ≠ i + 2) by omega)
    with hk | hk | hk | ⟨h1, h2, h3⟩ <;>
  simp (disch := omega) only [Equiv.Perm.mul_apply, tauP_apply, sw, if_pos, if_neg, ite_true, ite_false] <;> omega

lemma tt_far (i j : ℕ) (h : i + 1 < j ∨ j + 1 < i) : tauP i * tauP j = tauP j * tauP i := by
  ext ⟨k, m⟩ <;> simp only [Equiv.Perm.mul_apply, tauP_apply, sw] <;> split_ifs <;> omega

lemma st_far (i j : ℕ) (h : i + 1 < j ∨ j + 1 < i) : sigP i * tauP j = tauP j * sigP i := by
  ext ⟨k, m⟩ <;> simp only [Equiv.Perm.mul_apply, sigP_apply, tauP_apply, sw] <;> split_ifs <;> omega

lemma tt_inv (i : ℕ) : tauP i * tauP i = 1 := by
  ext ⟨k, m⟩ <;> simp only [Equiv.Perm.mul_apply, tauP_apply, sw, Equiv.Perm.one_apply] <;> split_ifs <;> omega

lemma st_ne (i : ℕ) : sigP i * tauP i ≠ tauP i * sigP i := by
  intro h
  have := congrArg (fun f => (f (i + 1, 0)).2) h
  simp (disch := omega) only [Equiv.Perm.mul_apply, sigP_apply, tauP_apply, sw, if_pos, if_neg, ite_true, ite_false] at this
  omega

lemma forb_ne : sigP 0 * tauP 1 * sigP 0 ≠ tauP 1 * sigP 0 * sigP 1 := by
  intro h
  have := congrArg (fun f => (f (1, 0)).2) h
  simp (disch := omega) only [Equiv.Perm.mul_apply, sigP_apply, tauP_apply, sw, if_pos, if_neg, ite_true, ite_false] at this
  omega

section Pres
variable {α : Type u} {R : GenWord α → GenWord α → Prop} {W : Type*} [Group W]

/-- evaluation of a word -/
def ev (g : α → W) (w : GenWord α) : W :=
  (w.map fun p => if p.2 then g p.1 else (g p.1)⁻¹).prod

lemma ev_append (g : α → W) (u v : GenWord α) : ev g (u ++ v) = ev g u * ev g v := by
  simp [ev]

lemma ev_resp (g : α → W) (hg : ∀ u v, R u v → ev g u = ev g v) {u v : GenWord α}
    (h : PresRel R u v) : ev g u = ev g v := by
  induction h with
  | rel h => exact hg _ _ h
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | mul_left w _ ih => rw [ev_append, ev_append, ih]
  | mul_right w _ ih => rw [ev_append, ev_append, ih]
  | inv_right a b => cases b <;> simp [ev]

/-- word class -/
def mkP (R : GenWord α → GenWord α → Prop) (w : GenWord α) : PresentedGrp α R := Quot.mk _ w

/-- lift to a group -/
def liftP (g : α → W) (hg : ∀ u v, R u v → ev g u = ev g v) : PresentedGrp α R →* W where
  toFun := Quot.lift (ev g) (fun _ _ h => ev_resp g hg h)
  map_one' := by
    show ev g [] = 1
    simp [ev]
  map_mul' x y := Quot.inductionOn x fun u => Quot.inductionOn y fun v =>
    ev_append g u v

lemma liftP_of (g : α → W) (hg : ∀ u v, R u v → ev g u = ev g v) (a : α) :
    liftP g hg (PresentedGrp.of a) = g a := by
  show ev g [(a, true)] = g a
  simp [ev]

lemma presHom_ext (f₁ f₂ : PresentedGrp α R →* W)
    (h : ∀ a, f₁ (PresentedGrp.of a) = f₂ (PresentedGrp.of a)) : f₁ = f₂ := by
  ext x
  induction x using Quot.ind with
  | mk w =>
    induction w with
    | nil => exact (map_one f₁).trans (map_one f₂).symm
    | cons p t ih =>
      have e : (Quot.mk (PresRel R) (p :: t) : PresentedGrp α R) =
          mkP R [p] * mkP R t := rfl
      rw [e, map_mul, map_mul]
      erw [ih]
      obtain ⟨a, b⟩ := p
      cases b
      · have e2 : mkP R [(a, false)] = (PresentedGrp.of a)⁻¹ := rfl
        rw [e2, map_inv, map_inv, h]
        rfl
      · show f₁ (PresentedGrp.of a) * _ = f₂ (PresentedGrp.of a) * _
        rw [h]
        rfl

lemma rel_eq {u v : GenWord α} (h : R u v) :
    (Quot.mk _ u : PresentedGrp α R) = Quot.mk _ v := Quot.sound (PresRel.rel h)

end Pres

lemma far_val {m : ℕ} {i j : Fin m} (h : far i j) : i.val + 1 < j.val ∨ j.val + 1 < i.val := h

-- relations in the symmetric group
lemma S_far {n : ℕ} {i j : Fin (n - 1)} (h : far i j) :
    symmGen (n := n) i * symmGen j = symmGen j * symmGen i :=
  rel_eq (SymmRel.of_braid (BraidRel.far_comm h))

lemma S_braid {n : ℕ} {i j : Fin (n - 1)} (h : adj i j) :
    symmGen (n := n) i * (symmGen j * symmGen i) = symmGen j * (symmGen i * symmGen j) :=
  rel_eq (SymmRel.of_braid (BraidRel.braid h))

lemma S_inv {n : ℕ} (i : Fin (n - 1)) : symmGen (n := n) i * symmGen i = 1 :=
  rel_eq (SymmRel.invol i)

lemma S_braid' {n : ℕ} {i j : Fin (n - 1)} (h : adj i j) :
    symmGen (n := n) i * symmGen j * symmGen i = symmGen j * symmGen i * symmGen j := by
  simpa only [mul_assoc] using S_braid h

-- the representation
lemma adj_cases {m : ℕ} {i j : Fin m} (h : adj i j) :
    j.val = i.val + 1 ∨ i.val = j.val + 1 := by
  rcases h with h | h <;> omega

lemma rep_braid (a b : ℕ) (h : b = a + 1 ∨ a = b + 1) :
    sigP a * (sigP b * sigP a) = sigP b * (sigP a * sigP b) := by
  rcases h with rfl | rfl
  · exact ss_braid1 a
  · exact (ss_braid1 b).symm

lemma rep_tbraid (a b : ℕ) (h : b = a + 1 ∨ a = b + 1) :
    tauP a * (tauP b * tauP a) = tauP b * (tauP a * tauP b) := by
  rcases h with rfl | rfl
  · exact tt_braid1 a
  · exact (tt_braid1 b).symm

lemma rep_mbraid (a b : ℕ) (h : b = a + 1 ∨ a = b + 1) :
    tauP a * (sigP b * tauP a) = tauP b * (sigP a * tauP b) := by
  rcases h with rfl | rfl
  · exact ts_braid1 a
  · exact ts_braid2 b

def repG {n : ℕ} : Fin (n - 1) ⊕ Fin (n - 1) → Equiv.Perm (ℕ × ℤ) :=
  Sum.elim (fun i => sigP i.val) (fun i => tauP i.val)

lemma rep_ok (n : ℕ) : ∀ u v, VBRel n u v → ev repG u = ev repG v := by
  intro u v h
  cases h with
  | real_far h => simpa [ev, repG] using ss_far _ _ (far_val h)
  | real_braid h => simpa [ev, repG] using rep_braid _ _ (adj_cases h)
  | virt_far h => simpa [ev, repG] using tt_far _ _ (far_val h)
  | virt_braid h => simpa [ev, repG] using rep_tbraid _ _ (adj_cases h)
  | virt_invol i => simpa [ev, repG] using tt_inv i.val
  | mixed h =>
    cases h with
    | mixed_far h => simpa [ev, repG] using st_far _ _ (far_val h)
    | mixed_braid h => simpa [ev, repG] using rep_mbraid _ _ (adj_cases h)

def repH (n : ℕ) : VirtualBraidGroup n →* Equiv.Perm (ℕ × ℤ) := liftP repG (rep_ok n)

-- forget and diag
def fgG {n : ℕ} : Fin (n - 1) ⊕ Fin (n - 1) → SymmGroup n :=
  Sum.elim (fun _ => 1) (fun i => symmGen i)

def dgG {n : ℕ} : Fin (n - 1) ⊕ Fin (n - 1) → SymmGroup n :=
  Sum.elim (fun i => symmGen i) (fun i => symmGen i)

lemma fg_ok (n : ℕ) : ∀ u v, VBRel n u v → ev (fgG (n := n)) u = ev fgG v := by
  intro u v h
  cases h with
  | real_far h => simp [ev, fgG]
  | real_braid h => simp [ev, fgG]
  | virt_far h => simpa [ev, fgG] using S_far h
  | virt_braid h => simpa [ev, fgG] using S_braid h
  | virt_invol i => simpa [ev, fgG] using S_inv i
  | mixed h =>
    cases h with
    | mixed_far h => simp [ev, fgG]
    | @mixed_braid i j h =>
      simp only [ev, fgG, List.map, List.prod_cons, List.prod_nil, Sum.elim_inl, Sum.elim_inr,
        ite_true, one_mul, mul_one]
      rw [S_inv, S_inv]

lemma dg_ok (n : ℕ) : ∀ u v, VBRel n u v → ev (dgG (n := n)) u = ev dgG v := by
  intro u v h
  cases h with
  | real_far h => simpa [ev, dgG] using S_far h
  | real_braid h => simpa [ev, dgG] using S_braid h
  | virt_far h => simpa [ev, dgG] using S_far h
  | virt_braid h => simpa [ev, dgG] using S_braid h
  | virt_invol i => simpa [ev, dgG] using S_inv i
  | mixed h =>
    cases h with
    | mixed_far h => simpa [ev, dgG] using S_far h
    | mixed_braid h => simpa [ev, dgG] using S_braid h

def fgH (n : ℕ) : VirtualBraidGroup n →* SymmGroup n := liftP fgG (fg_ok n)
def dgH (n : ℕ) : VirtualBraidGroup n →* SymmGroup n := liftP dgG (dg_ok n)

lemma VT_far {n : ℕ} {i j : Fin (n - 1)} (h : far i j) :
    vbTau (n := n) i * vbTau j = vbTau j * vbTau i := rel_eq (VBRel.virt_far h)
lemma VT_braid {n : ℕ} {i j : Fin (n - 1)} (h : adj i j) :
    vbTau (n := n) i * (vbTau j * vbTau i) = vbTau j * (vbTau i * vbTau j) :=
  rel_eq (VBRel.virt_braid h)
lemma VT_inv {n : ℕ} (i : Fin (n - 1)) : vbTau (n := n) i * vbTau i = 1 :=
  rel_eq (VBRel.virt_invol i)
lemma VS_far {n : ℕ} {i j : Fin (n - 1)} (h : far i j) :
    vbSigma (n := n) i * vbSigma j = vbSigma j * vbSigma i := rel_eq (VBRel.real_far h)
lemma VS_braid {n : ℕ} {i j : Fin (n - 1)} (h : adj i j) :
    vbSigma (n := n) i * (vbSigma j * vbSigma i) = vbSigma j * (vbSigma i * vbSigma j) :=
  rel_eq (VBRel.real_braid h)

lemma iS_ok (n : ℕ) : ∀ u v, SymmRel n u v →
    ev (fun i : Fin (n - 1) => vbTau (n := n) i) u = ev (fun i => vbTau i) v := by
  intro u v h
  cases h with
  | of_braid h =>
    cases h with
    | far_comm h => simpa [ev] using VT_far h
    | braid h => simpa [ev] using VT_braid h
  | invol i => simpa [ev] using VT_inv i

lemma iB_ok (n : ℕ) : ∀ u v, BraidRel n u v →
    ev (fun i : Fin (n - 1) => vbSigma (n := n) i) u = ev (fun i => vbSigma i) v := by
  intro u v h
  cases h with
  | far_comm h => simpa [ev] using VS_far h
  | braid h => simpa [ev] using VS_braid h

def iSH (n : ℕ) : SymmGroup n →* VirtualBraidGroup n := liftP _ (iS_ok n)
def iBH (n : ℕ) : BraidGroup n →* VirtualBraidGroup n := liftP _ (iB_ok n)

lemma small_fin {n : ℕ} (hn : n ≤ 2) (i : Fin (n - 1)) : i.val = 0 := by
  have := i.isLt; omega

lemma back_ok (n : ℕ) (hn : n ≤ 2) : ∀ u v, VBRel n u v →
    ev (Sum.elim (fun i : Fin (n - 1) => braidGen (n := n) i) (fun _ => 1)) u =
      ev (Sum.elim (fun i : Fin (n - 1) => braidGen (n := n) i) (fun _ => 1)) v := by
  intro u v h
  cases h with
  | @real_far i j h => exfalso; have := small_fin hn i; have := small_fin hn j; unfold far at h; omega
  | @real_braid i j h => exfalso; have := small_fin hn i; have := small_fin hn j; unfold adj at h; omega
  | @virt_far i j h => exfalso; have := small_fin hn i; have := small_fin hn j; unfold far at h; omega
  | @virt_braid i j h => exfalso; have := small_fin hn i; have := small_fin hn j; unfold adj at h; omega
  | virt_invol i => simp [ev]
  | mixed h =>
    exfalso
    cases h with
    | @mixed_far i j h => have := small_fin hn i; have := small_fin hn j; unfold far at h; omega
    | @mixed_braid i j h => have := small_fin hn i; have := small_fin hn j; unfold adj at h; omega

lemma fg_iS (n : ℕ) : (fgH n).comp (iSH n) = MonoidHom.id _ := by
  apply presHom_ext
  intro a
  simp only [MonoidHom.comp_apply, MonoidHom.id_apply, iSH, fgH, liftP_of]
  show liftP fgG (fg_ok n) (PresentedGrp.of (Sum.inr a)) = _
  rw [liftP_of]; rfl

lemma forb_ok_d (n : ℕ) : ∀ u v, ForbiddenVBRel n u v → ev (dgG (n := n)) u = ev dgG v := by
  intro u v h
  cases h with
  | of_vb h => exact dg_ok n u v h
  | forbidden hn =>
    simpa [ev, dgG] using S_braid (n := n) (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩)
      (Or.inl rfl)

lemma forb_ok_f (n : ℕ) : ∀ u v, ForbiddenVBRel n u v → ev (fgG (n := n)) u = ev fgG v := by
  intro u v h
  cases h with
  | of_vb h => exact fg_ok n u v h
  | forbidden hn => simp [ev, fgG]

end OMA.S_mo_348223.Pf

open OMA.S_mo_348223 OMA.S_mo_348223.Pf in
theorem OMA.solution : type_of% @OMA.S_mo_348223.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro G H _ _ π
    refine ⟨Monoid.Coprod G H, inferInstance, Monoid.Coprod.inl, Monoid.Coprod.inr,
      Monoid.Coprod.lift π (MonoidHom.id H), Monoid.Coprod.lift 1 (MonoidHom.id H),
      Monoid.Coprod.inl_injective, Monoid.Coprod.inr_injective,
      fun g => by simp, fun h => by simp, fun g => by simp, fun h => by simp, ?_⟩
    intro W _ fG fH
    refine ⟨Monoid.Coprod.lift fG fH, ⟨fun g => by simp, fun h => by simp⟩, ?_⟩
    rintro Φ ⟨h1, h2⟩
    apply Monoid.Coprod.hom_ext
    · ext g; simp [h1]
    · ext h; simp [h2]
  · intro n
    have hfS : ∀ s, fgH n (iSH n s) = s := fun s => DFunLike.congr_fun (fg_iS n) s
    refine ⟨iBH n, iSH n, dgH n, fgH n, fun i => liftP_of _ _ i, fun i => liftP_of _ _ i,
      fun i => liftP_of _ _ _, fun i => liftP_of _ _ _,
      fun i => liftP_of _ _ _, fun i => liftP_of _ _ _, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro a b hab
      rw [← hfS a, ← hfS b, hab]
    · intro hn
      let back : VirtualBraidGroup n →* BraidGroup n := liftP _ (back_ok n hn)
      have hb : back.comp (iBH n) = MonoidHom.id _ := by
        apply presHom_ext
        intro a
        show back (iBH n (PresentedGrp.of a)) = PresentedGrp.of a
        rw [show iBH n (PresentedGrp.of a) = PresentedGrp.of (Sum.inl a) from liftP_of _ _ a]
        exact liftP_of _ _ _
      intro a b hab
      have := congrArg back hab
      have h1 := DFunLike.congr_fun hb a
      have h2 := DFunLike.congr_fun hb b
      simp only [MonoidHom.comp_apply, MonoidHom.id_apply] at h1 h2
      rw [← h1, ← h2]; exact this
    · intro x
      refine ⟨(x * (iSH n (fgH n x))⁻¹, fgH n x), ⟨?_, ?_⟩, ?_⟩
      · simp [hfS]
      · simp
      · rintro ⟨p1, p2⟩ ⟨hp1, hp2⟩
        have : fgH n x = p2 := by
          rw [hp2, map_mul, hp1, hfS, one_mul]
        subst this
        simp only at hp2
        refine Prod.ext ?_ rfl
        show p1 = x * (iSH n (fgH n x))⁻¹
        rw [eq_mul_inv_iff_mul_eq]
        exact hp2.symm
    · intro u v h
      cases h <;> rfl
    · intro u v h
      cases h <;> rfl
    · intro i h
      have := congrArg (repH n) h
      simp only [map_mul] at this
      exact st_ne i.val this
  · intro n hn
    refine ⟨⟨liftP _ (forb_ok_d n), liftP _ (forb_ok_f n), fun i => liftP_of _ _ _,
      fun i => liftP_of _ _ _, fun i => liftP_of _ _ _, fun i => liftP_of _ _ _⟩, ?_⟩
    intro i0 i1 h
    have := congrArg (repH n) h
    simp only [map_mul] at this
    exact forb_ne this
