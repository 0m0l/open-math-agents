import OMAStatements.S_mo_285248
import Mathlib.Tactic
import Mathlib.Algebra.Group.InjSurj
import Mathlib.Data.Fin.Tuple.Basic

namespace OMA.Mo285248
open OMA.S_mo_285248

private theorem commProd_congr {H : Type*} [Group H] {n : Nat}
    (a b a' b' : Fin n → H)
    (h : ∀ i, OMA.S_mo_285248.commutator (a i) (b i) =
      OMA.S_mo_285248.commutator (a' i) (b' i)) :
    commProd n a b = commProd n a' b' := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [commProd, commProd, ih _ _ _ _ (fun i => h i.castSucc), h (Fin.last n)]

private theorem map_prod {H K : Type*} [Group H] [Group K] (p : H →* K)
    (n : Nat) (a b : Fin n → H) :
    p (commProd n a b) = commProd n (fun i => p (a i)) (fun i => p (b i)) := by
  induction n with
  | zero => exact map_one p
  | succ n ih => simp only [commProd, OMA.S_mo_285248.commutator, map_mul, map_inv, ih]

variable {H K : Type*} [Group H] [Group K]

private theorem comm_swap (x y : H) :
    OMA.S_mo_285248.commutator y x = (OMA.S_mo_285248.commutator x y)⁻¹ := by
  unfold OMA.S_mo_285248.commutator
  group

private theorem comm_central_left (x y z : H) (hz : ∀ t : H, Commute z t) :
    OMA.S_mo_285248.commutator (z * x) y = OMA.S_mo_285248.commutator x y := by
  unfold OMA.S_mo_285248.commutator
  calc
    _ = (z * (x * y * x⁻¹)) * z⁻¹ * y⁻¹ := by group
    _ = _ := by rw [(hz _).eq]; group

private theorem comm_central (x y z w : H)
    (hz : ∀ t : H, Commute z t) (hw : ∀ t : H, Commute w t) :
    OMA.S_mo_285248.commutator (z * x) (w * y) = OMA.S_mo_285248.commutator x y := by
  rw [comm_central_left _ _ _ hz, comm_swap (w * y) x,
    comm_central_left _ _ _ hw, comm_swap y x]

private theorem same_fibers (E : CentralExtension H K) {n : Nat}
    (a b a' b' : Fin n → H)
    (ha : ∀ i, E.p (a i) = E.p (a' i)) (hb : ∀ i, E.p (b i) = E.p (b' i)) :
    commProd n a b = commProd n a' b' := by
  apply commProd_congr
  intro i
  have hz : ∀ t : H, Commute (a i * (a' i)⁻¹) t :=
    E.central_ker _ (by simp [ha i])
  have hw : ∀ t : H, Commute (b i * (b' i)⁻¹) t :=
    E.central_ker _ (by simp [hb i])
  simpa using comm_central (a' i) (b' i) _ _ hz hw

private theorem char_of_lifts (E : CentralExtension H K) {n : Nat} (β : SurfaceRep n K)
    (a b : Fin n → H) (ha : ∀ i, E.p (a i) = β.a i)
    (hb : ∀ i, E.p (b i) = β.b i) :
    IsCharClass E β (commProd n a b) := by
  refine ⟨?_, fun a' b' ha' hb' => same_fibers E a' b' a b ?_ ?_⟩
  · rw [map_prod]
    simpa only [ha, hb] using β.rel
  · intro i
    rw [ha', ha]
  · intro i
    rw [hb', hb]

private theorem cocycle_mul (s : K → H) (x y : K) :
    sectionCocycle s x y * s (x * y) = s x * s y := by
  unfold sectionCocycle
  group

private theorem bar_mul (s : K → H) (l : List K) (acc : K) :
    barPrefixEval (sectionCocycle s) acc l * s (acc * l.prod) =
      s acc * (l.map s).prod := by
  induction l generalizing acc with
  | nil => simp [barPrefixEval]
  | cons x l ih =>
    simp only [barPrefixEval, List.prod_cons, List.map_cons, ← mul_assoc acc]
    rw [mul_assoc, ih, ← mul_assoc, cocycle_mul, mul_assoc]

private theorem word_prod (n : Nat) (a b : Fin n → K) :
    (boundaryWord n a b).prod = commProd n a b := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [boundaryWord, commProd, List.prod_append, List.prod_cons, List.prod_nil,
      ih, OMA.S_mo_285248.commutator, mul_one, mul_assoc]

private theorem inv_pair (s : K → H) (hs : s 1 = 1) (x : K) :
    s x⁻¹ = (s x)⁻¹ * sectionCocycle s x x⁻¹ := by
  simp only [sectionCocycle, mul_inv_cancel, hs, inv_one, mul_one]
  group

private theorem word_map_prod (s : K → H) (hs : s 1 = 1)
    (hc : ∀ x y t, Commute (sectionCocycle s x y) t)
    (n : Nat) (a b : Fin n → K) :
    ((boundaryWord n a b).map s).prod =
      commProd n (fun i => s (a i)) (fun i => s (b i)) *
      invPairEval (sectionCocycle s) n a b := by
  induction n with
  | zero => simp [boundaryWord, commProd, invPairEval]
  | succ n ih =>
    simp only [boundaryWord, List.map_append, List.prod_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, ih, commProd, invPairEval]
    let x := a (Fin.last n)
    let y := b (Fin.last n)
    let d := invPairEval (sectionCocycle s) n
      (fun i => a i.castSucc) (fun i => b i.castSucc)
    let c := commProd n (fun i => s (a i.castSucc)) (fun i => s (b i.castSucc))
    change (c * d) * (s x * (s y * (s x⁻¹ * s y⁻¹))) =
      (c * OMA.S_mo_285248.commutator (s x) (s y)) *
        (d * (sectionCocycle s x x⁻¹ * sectionCocycle s y y⁻¹))
    have hd : ∀ t : H, Commute d t := by
      dsimp [d]
      generalize (fun i : Fin n => a i.castSucc) = a₀
      generalize (fun i : Fin n => b i.castSucc) = b₀
      intro t
      clear c d x y ih a b
      induction n with
      | zero => exact Commute.one_left t
      | succ n ih =>
        exact (ih _ _).mul_left ((hc _ _ _).mul_left (hc _ _ _))
    have hxy : s x * (s y * (s x⁻¹ * s y⁻¹)) =
        OMA.S_mo_285248.commutator (s x) (s y) *
          (sectionCocycle s x x⁻¹ * sectionCocycle s y y⁻¹) := by
      rw [inv_pair s hs x, inv_pair s hs y]
      unfold OMA.S_mo_285248.commutator
      calc
        _ = (s x * s y * (s x)⁻¹) *
            (sectionCocycle s x x⁻¹ * (s y)⁻¹) * sectionCocycle s y y⁻¹ := by group
        _ = _ := by rw [(hc x x⁻¹ (s y)⁻¹).eq]; group
    rw [hxy, ← mul_assoc, mul_assoc c, (hd _).eq, ← mul_assoc c, mul_assoc]

private theorem eval_section (s : K → H) (hs : s 1 = 1)
    (hc : ∀ x y t, Commute (sectionCocycle s x y) t)
    {n : Nat} (β : SurfaceRep n K) :
    fundamentalCycleEval (sectionCocycle s) β =
      commProd n (fun i => s (β.a i)) (fun i => s (β.b i)) := by
  have h := bar_mul s (boundaryWord n β.a β.b) 1
  rw [word_prod, β.rel, one_mul, hs, mul_one, one_mul, word_map_prod s hs hc] at h
  simp [fundamentalCycleEval, h]

private theorem part1 : Part1 := by
  intro H K _ _ E n β
  classical
  let a : Fin n → H := fun i => Classical.choose (E.surj (β.a i))
  let b : Fin n → H := fun i => Classical.choose (E.surj (β.b i))
  have ha : ∀ i, E.p (a i) = β.a i := fun i => Classical.choose_spec (E.surj (β.a i))
  have hb : ∀ i, E.p (b i) = β.b i := fun i => Classical.choose_spec (E.surj (β.b i))
  have h := char_of_lifts E β a b ha hb
  refine ⟨⟨_, h, fun c hc => (hc.2 a b ha hb).symm⟩, ?_⟩
  intro c hc
  have he := hc.2 a b ha hb
  refine ⟨⟨⟨⟨a, b, ha, hb, fun i => E.central_ker _ h.1 _,
    fun i => E.central_ker _ h.1 _⟩⟩, fun L => hc.2 _ _ L.covers_a L.covers_b⟩,
    ⟨?_, ?_⟩, ?_, ?_⟩
  · rintro ⟨L, hLa, hLb⟩
    exact (hc.2 _ _ hLa hLb).symm.trans L.rel
  · intro hc₁
    exact ⟨⟨a, b, he.trans hc₁⟩, ha, hb⟩
  · intro s hs hs₁
    have hk (x y : K) : E.p (sectionCocycle s x y) = 1 := by
      simp [sectionCocycle, hs]
    have hz (x y : K) (t : H) : Commute (sectionCocycle s x y) t :=
      E.central_ker _ (hk x y) t
    refine ⟨hk, ?_, (eval_section s hs₁ hz β).trans (hc.2 _ _ (fun i => hs _) (fun i => hs _))⟩
    intro x y z
    apply mul_right_cancel (b := s (x * y * z))
    calc
      _ = (s x * s y) * s z := by rw [mul_assoc, cocycle_mul, ← mul_assoc, cocycle_mul]
      _ = _ := by
        rw [mul_assoc x y z, mul_assoc (sectionCocycle s y z),
          cocycle_mul, ← mul_assoc (sectionCocycle s y z),
          (hz y z (s x)).eq, mul_assoc (s x) (sectionCocycle s y z), cocycle_mul,
          mul_assoc (s x) (s y)]
  · intro f hf hk
    have hz (x : K) (t : H) : Commute (f x) t := E.central_ker _ (hk x) t
    have hω : coboundary2 f = sectionCocycle f := by
      funext x y
      unfold coboundary2 sectionCocycle
      rw [mul_assoc, ← (hz x _).eq, ← mul_assoc, (hz y (f x)).eq]
    have hcz (x y : K) (t : H) : Commute (sectionCocycle f x y) t :=
      ((hz x t).mul_left (hz y t)).mul_left (hz (x * y) t).inv_left
    rw [hω, eval_section f hf hcz β]
    have hcomm (x y : K) : OMA.S_mo_285248.commutator (f x) (f y) =
        OMA.S_mo_285248.commutator (1 : H) 1 := by
      simpa using comm_central (1 : H) 1 (f x) (f y) (hz x) (hz y)
    calc
      _ = commProd n (fun _ => (1 : H)) (fun _ => 1) :=
        commProd_congr _ _ _ _ (fun i => hcomm _ _)
      _ = 1 := by
        clear β a b ha hb h he hc
        induction n with
        | zero => rfl
        | succ n ih => simp [commProd, OMA.S_mo_285248.commutator, ih]

private theorem get_lifts (E : CentralExtension H K) {n : Nat} (β : SurfaceRep n K) :
    ∃ a b : Fin n → H, (∀ i, E.p (a i) = β.a i) ∧ (∀ i, E.p (b i) = β.b i) := by
  choose a ha using fun i : Fin n => E.surj (β.a i)
  choose b hb using fun i : Fin n => E.surj (β.b i)
  exact ⟨a, b, ha, hb⟩

private def map_rep {J : Type*} [Group J] (p : K →* J) {n : Nat}
    (β : SurfaceRep n K) : SurfaceRep n J :=
  ⟨fun i => p (β.a i), fun i => p (β.b i), by rw [← map_prod, β.rel, map_one]⟩

private def conj_hom (h : H) : H →* H where
  toFun x := h * x * h⁻¹
  map_one' := by group
  map_mul' x y := by group

private theorem commProd_append (n m : Nat) (a b : Fin (n + m) → H) :
    commProd (n + m) a b =
      commProd n (fun i => a (Fin.castAdd m i)) (fun i => b (Fin.castAdd m i)) *
      commProd m (fun i => a (Fin.natAdd n i)) (fun i => b (Fin.natAdd n i)) := by
  induction m with
  | zero => simp [commProd]
  | succ m ih =>
    have h₁ (i : Fin m) : (Fin.natAdd n i).castSucc = Fin.natAdd n i.castSucc := rfl
    have h₂ : Fin.natAdd n (Fin.last m) = Fin.last (n + m) := rfl
    conv_lhs =>
      change commProd (n + m) (fun i => a i.castSucc) (fun i => b i.castSucc) *
        OMA.S_mo_285248.commutator (a (Fin.last (n + m))) (b (Fin.last (n + m)))
    rw [ih]
    conv_rhs => arg 2; rw [commProd]
    simp only [Fin.castSucc_castAdd, h₁, h₂, mul_assoc]

private theorem commProd_cons (n : Nat) (a b : Fin (n + 1) → H) :
    commProd (n + 1) a b = OMA.S_mo_285248.commutator (a 0) (b 0) *
      commProd n (fun i => a i.succ) (fun i => b i.succ) := by
  induction n with
  | zero => simp [commProd]
  | succ n ih =>
    conv_lhs => rw [commProd, ih]
    conv_rhs => rw [commProd]
    simp only [Fin.castSucc_zero, Fin.succ_last, Fin.castSucc_succ, mul_assoc]

private theorem commProd_rev (n : Nat) (a b : Fin n → H) :
    commProd n (fun i => b i.rev) (fun i => a i.rev) = (commProd n a b)⁻¹ := by
  induction n with
  | zero => simp [commProd]
  | succ n ih =>
    rw [commProd_cons, commProd, mul_inv_rev]
    simp only [Fin.rev_zero, Fin.rev_succ]
    rw [ih (fun i => a i.castSucc) (fun i => b i.castSucc),
      comm_swap (a (Fin.last n)) (b (Fin.last n))]

private theorem twist_a (x y : H) :
    OMA.S_mo_285248.commutator (x * y) y = OMA.S_mo_285248.commutator x y := by
  unfold OMA.S_mo_285248.commutator
  group

private theorem twist_b (x y : H) :
    OMA.S_mo_285248.commutator x (y * x) = OMA.S_mo_285248.commutator x y := by
  unfold OMA.S_mo_285248.commutator
  group

private theorem part2 : Part2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro H K _ _ E n β c h hc
    obtain ⟨u, hu⟩ := E.surj h
    obtain ⟨a, b, ha, hb⟩ := get_lifts E β
    let β' := map_rep (conj_hom h) β
    have h' := char_of_lifts E β' (fun i => conj_hom u (a i)) (fun i => conj_hom u (b i))
      (by intro i; change E.p (u * a i * u⁻¹) = h * β.a i * h⁻¹; simp [hu, ha])
      (by intro i; change E.p (u * b i * u⁻¹) = h * β.b i * h⁻¹; simp [hu, hb])
    rw [← map_prod, hc.2 a b ha hb] at h'
    have huc : conj_hom u c = c := by
      change u * c * u⁻¹ = c
      rw [← E.central_ker c hc.1 u]
      group
    exact ⟨β', fun _ => rfl, fun _ => rfl, huc ▸ h'⟩
  · intro H K H' K' _ _ _ _ E E' p q h n β c hc
    obtain ⟨a, b, ha, hb⟩ := get_lifts E β
    let β' := map_rep q β
    have h' := char_of_lifts E' β' (fun i => p (a i)) (fun i => p (b i))
      (by intro i; exact (h _).trans (congrArg q (ha i)))
      (by intro i; exact (h _).trans (congrArg q (hb i)))
    rw [← map_prod, hc.2 a b ha hb] at h'
    exact ⟨β', fun _ => rfl, fun _ => rfl, h'⟩
  · intro H K _ _ E n m β γ c d hc hd
    let β' : SurfaceRep (n + m) K :=
      ⟨Fin.append β.a γ.a, Fin.append β.b γ.b, by
        rw [commProd_append]
        simp only [Fin.append_left, Fin.append_right, β.rel, γ.rel, mul_one]⟩
    obtain ⟨a, b, ha, hb⟩ := get_lifts E β
    obtain ⟨a', b', ha', hb'⟩ := get_lifts E γ
    have h' := char_of_lifts E β' (Fin.append a a') (Fin.append b b')
      (Fin.addCases (fun i => by simpa [β'] using ha i) (fun i => by simpa [β'] using ha' i))
      (Fin.addCases (fun i => by simpa [β'] using hb i) (fun i => by simpa [β'] using hb' i))
    rw [commProd_append] at h'
    simp only [Fin.append_left, Fin.append_right, hc.2 a b ha hb, hd.2 a' b' ha' hb'] at h'
    refine ⟨β', ?_, ?_, h'⟩
    · intro i
      exact ⟨Fin.append_left _ _ _, Fin.append_left _ _ _⟩
    · intro i
      exact ⟨Fin.append_right _ _ _, Fin.append_right _ _ _⟩
  · intro H K _ _ E n β c k hc
    obtain ⟨a, b, ha, hb⟩ := get_lifts E β
    have pa {J : Type} [Group J] (u v : Fin n → J) :
        commProd n (fun i => if i = k then u i * v i else u i) v = commProd n u v := by
      apply commProd_congr
      intro i
      split_ifs
      · exact twist_a _ _
      · rfl
    have pb {J : Type} [Group J] (u v : Fin n → J) :
        commProd n u (fun i => if i = k then v i * u i else v i) = commProd n u v := by
      apply commProd_congr
      intro i
      split_ifs
      · exact twist_b _ _
      · rfl
    let βa : SurfaceRep n K :=
      ⟨fun i => if i = k then β.a i * β.b i else β.a i, β.b, (pa β.a β.b).trans β.rel⟩
    let βb : SurfaceRep n K :=
      ⟨β.a, fun i => if i = k then β.b i * β.a i else β.b i, (pb β.a β.b).trans β.rel⟩
    have hA := char_of_lifts E βa (fun i => if i = k then a i * b i else a i) b
      (by
        intro i
        change E.p (if _ then _ else _) = (if _ then _ else _)
        split_ifs <;> simp [ha, hb]) hb
    have hB := char_of_lifts E βb a (fun i => if i = k then b i * a i else b i) ha
      (by
        intro i
        change E.p (if _ then _ else _) = (if _ then _ else _)
        split_ifs <;> simp [ha, hb])
    rw [pa, hc.2 a b ha hb] at hA
    rw [pb, hc.2 a b ha hb] at hB
    exact ⟨⟨βa, fun _ => rfl, fun _ => rfl, hA⟩,
      ⟨βb, fun _ => rfl, fun _ => rfl, hB⟩⟩
  · intro H K _ _ E n β c hc
    obtain ⟨a, b, ha, hb⟩ := get_lifts E β
    let β' : SurfaceRep n K :=
      ⟨fun i => β.b i.rev, fun i => β.a i.rev, by rw [commProd_rev, β.rel, inv_one]⟩
    have h' := char_of_lifts E β' (fun i => b i.rev) (fun i => a i.rev)
      (fun i => hb i.rev) (fun i => ha i.rev)
    rw [commProd_rev, hc.2 a b ha hb] at h'
    exact ⟨β', fun _ => ⟨rfl, rfl⟩, h'⟩

private def adForm (q : UnitQuat) : Mat3 :=
  ⟨q.w*q.w + q.x*q.x - q.y*q.y - q.z*q.z, 2*(q.x*q.y - q.w*q.z),
    2*(q.x*q.z + q.w*q.y), 2*(q.x*q.y + q.w*q.z),
    q.w*q.w - q.x*q.x + q.y*q.y - q.z*q.z, 2*(q.y*q.z - q.w*q.x),
    2*(q.x*q.z - q.w*q.y), 2*(q.y*q.z + q.w*q.x),
    q.w*q.w - q.x*q.x - q.y*q.y + q.z*q.z⟩

private theorem ad_eq (q : UnitQuat) : so3Ad q = adForm q := by
  simp only [so3Ad, adForm, Mat3.mk.injEq]
  have h := q.norm_sq
  exact ⟨by linarith, trivial, trivial, trivial, by linarith, trivial, trivial, trivial, by linarith⟩

set_option maxHeartbeats 1500000 in
private theorem ad_mul (p q : UnitQuat) :
    so3Ad (p * q) = matMul (so3Ad p) (so3Ad q) := by
  change so3Ad (qMul p q) = _
  simp only [ad_eq, adForm, matMul, qMul, Mat3.mk.injEq]
  exact ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩

private theorem ad_one : so3Ad (1 : UnitQuat) = matOne := by
  change so3Ad qOne = matOne
  simp [so3Ad, qOne, matOne]

private theorem ad_inv (q : UnitQuat) : so3Ad q⁻¹ = matTranspose (so3Ad q) := by
  change so3Ad (qInv q) = _
  simp only [so3Ad, qInv, matTranspose, Mat3.mk.injEq]
  exact ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩

private theorem ad_ortho (q : UnitQuat) :
    matMul (matTranspose (so3Ad q)) (so3Ad q) = matOne := by
  rw [← ad_inv, ← ad_mul, inv_mul_cancel, ad_one]

set_option maxHeartbeats 1500000 in
private theorem ad_det (q : UnitQuat) : matDet (so3Ad q) = 1 := by
  rw [ad_eq]
  calc
    matDet (adForm q) = (q.w*q.w + q.x*q.x + q.y*q.y + q.z*q.z)^3 := by
      unfold matDet adForm
      ring
    _ = 1 := by rw [q.norm_sq]; norm_num

private theorem mat_assoc (A B C : Mat3) :
    matMul (matMul A B) C = matMul A (matMul B C) := by
  simp only [matMul, Mat3.mk.injEq]
  exact ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩

private theorem mat_one_mul (A : Mat3) : matMul matOne A = A := by
  cases A
  simp [matMul, matOne]

private theorem mat_mul_one (A : Mat3) : matMul A matOne = A := by
  cases A
  simp [matMul, matOne]

private abbrev spinGroup : Group SO3SpinImage where
  mul A B := ⟨matMul A.val B.val, by
    obtain ⟨p, hp⟩ := A.property
    obtain ⟨q, hq⟩ := B.property
    exact ⟨p * q, by rw [ad_mul, hp, hq]⟩⟩
  one := ⟨matOne, ⟨1, ad_one⟩⟩
  inv A := ⟨matTranspose A.val, by
    obtain ⟨q, hq⟩ := A.property
    exact ⟨q⁻¹, by rw [ad_inv, hq]⟩⟩
  mul_assoc A B C := Subtype.ext (mat_assoc A.val B.val C.val)
  one_mul A := Subtype.ext (mat_one_mul A.val)
  mul_one A := Subtype.ext (mat_mul_one A.val)
  inv_mul_cancel A := by
    obtain ⟨q, hq⟩ := A.property
    apply Subtype.ext
    change matMul (matTranspose A.val) A.val = matOne
    rw [← hq]
    exact ad_ortho q

private theorem ad_neg : so3Ad qNegOne = matOne := by
  norm_num [so3Ad, qNegOne, matOne, Mat3.mk.injEq]

private theorem ad_kernel (q : UnitQuat) :
    so3Ad q = matOne ↔ q = qOne ∨ q = qNegOne := by
  constructor
  · intro h
    have h₀ := congrArg Mat3.m00 h
    have h₁ := congrArg Mat3.m11 h
    change 1 - 2 * (q.y * q.y + q.z * q.z) = 1 at h₀
    change 1 - 2 * (q.x * q.x + q.z * q.z) = 1 at h₁
    have hx : q.x = 0 := (mul_eq_zero.mp (by
      nlinarith only [h₁, mul_self_nonneg q.x, mul_self_nonneg q.z])).elim id id
    have hy : q.y = 0 := (mul_eq_zero.mp (by
      nlinarith only [h₀, mul_self_nonneg q.y, mul_self_nonneg q.z])).elim id id
    have hz : q.z = 0 := (mul_eq_zero.mp (by
      nlinarith only [h₀, mul_self_nonneg q.y, mul_self_nonneg q.z])).elim id id
    have hn := q.norm_sq
    simp [hx, hy, hz] at hn
    have hw : (q.w - 1) * (q.w + 1) = 0 := by nlinarith only [hn]
    rcases mul_eq_zero.mp hw with hw | hw
    · left
      cases q
      simp only [qOne, UnitQuat.mk.injEq] at *
      exact ⟨sub_eq_zero.mp hw, hx, hy, hz⟩
    · right
      cases q
      simp only [qNegOne, UnitQuat.mk.injEq] at *
      exact ⟨by linarith, hx, hy, hz⟩
  · rintro (rfl | rfl)
    · exact ad_one
    · exact ad_neg

private theorem qneg_central (q : UnitQuat) : qNegOne * q = q * qNegOne := by
  change qMul qNegOne q = qMul q qNegOne
  simp only [qMul, qNegOne, UnitQuat.mk.injEq]
  exact ⟨by ring, by ring, by ring, by ring⟩

private def spinExt : @CentralExtension UnitQuat SO3SpinImage _ spinGroup :=
  letI : Group SO3SpinImage := spinGroup
  { p :=
      { toFun := fun q => ⟨so3Ad q, ⟨q, rfl⟩⟩
        map_one' := Subtype.ext ad_one
        map_mul' := fun p q => Subtype.ext (ad_mul p q) }
    surj := fun A => by
      obtain ⟨q, hq⟩ := A.property
      exact ⟨q, Subtype.ext hq⟩
    central_ker := fun q h x => by
      rcases (ad_kernel q).mp (congrArg Subtype.val h) with hq | hq
      · change q = (1 : UnitQuat) at hq
        rw [hq, one_mul, mul_one]
      · rw [hq, qneg_central] }

private def quatI : UnitQuat := ⟨0, 1, 0, 0, by norm_num⟩
private def quatJ : UnitQuat := ⟨0, 0, 1, 0, by norm_num⟩

private theorem quat_comm :
    OMA.S_mo_285248.commutator quatI quatJ = qNegOne := by
  change qMul (qMul (qMul quatI quatJ) (qInv quatI)) (qInv quatJ) = qNegOne
  norm_num [qMul, qInv, quatI, quatJ, qNegOne, UnitQuat.mk.injEq]

private theorem ones_prod (n : Nat) :
    commProd n (fun _ => (1 : H)) (fun _ => 1) = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [commProd, OMA.S_mo_285248.commutator, ih]

private theorem part3 : Part3 := by
  refine ⟨fun q => ⟨ad_ortho q, ad_det q⟩, ?_⟩
  let _ : Group SO3SpinImage := spinGroup
  let E := spinExt
  have hn : qNegOne ≠ qOne := by
    intro h
    have hw := congrArg UnitQuat.w h
    norm_num [qNegOne, qOne] at hw
  have hk (q : UnitQuat) : E.p q = 1 ↔ q = qOne ∨ q = qNegOne :=
    ⟨fun h => (ad_kernel q).mp (congrArg Subtype.val h),
     fun h => Subtype.ext ((ad_kernel q).mpr h)⟩
  refine ⟨spinGroup, E, fun _ _ => rfl, rfl, fun _ => rfl, fun _ => rfl, hn, hk, ?_⟩
  intro g hg
  let β₀ : SurfaceRep g UnitQuat := ⟨fun _ => 1, fun _ => 1, ones_prod g⟩
  let γ₀ := map_rep E.p β₀
  refine ⟨⟨γ₀, ?_, β₀, fun _ => rfl, fun _ => rfl⟩, ?_⟩
  · change IsCharClass E γ₀ (1 : UnitQuat)
    simpa only [β₀, ones_prod] using
      (char_of_lifts E γ₀ β₀.a β₀.b (fun _ => rfl) (fun _ => rfl))
  · cases g with
    | zero => omega
    | succ n =>
      let a : Fin (n + 1) → UnitQuat := fun i => if i = Fin.last n then quatI else 1
      let b : Fin (n + 1) → UnitQuat := fun i => if i = Fin.last n then quatJ else 1
      have hp : commProd (n + 1) a b = qNegOne := by
        rw [commProd]
        simp [a, b, Fin.castSucc_ne_last, ones_prod, quat_comm]
      let β : SurfaceRep (n + 1) SO3SpinImage :=
        ⟨fun i => E.p (a i), fun i => E.p (b i), by
          rw [← map_prod, hp, (hk qNegOne).mpr (Or.inr rfl)]⟩
      have hc := char_of_lifts E β a b (fun _ => rfl) (fun _ => rfl)
      rw [hp] at hc
      refine ⟨β, hc, ?_⟩
      rintro ⟨L, ha, hb⟩
      exact hn ((hc.2 L.a L.b ha hb).symm.trans L.rel)

end OMA.Mo285248

theorem OMA.solution : type_of% @OMA.S_mo_285248.main :=
  ⟨OMA.Mo285248.part1, OMA.Mo285248.part2, OMA.Mo285248.part3⟩
