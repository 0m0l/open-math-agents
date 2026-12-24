import OMAStatements.S_mo_468373
import Mathlib

open OMA.S_mo_468373

namespace Toric

variable {a b c : Vec3}

lemma separate (hd : det3 a b c ≠ 0) (m : Vec3)
    (ha : dot3 m a = 0) (hb : dot3 m b = 0) (hc : dot3 m c = 0) :
    m = (0,0,0) := by
  unfold dot3 at ha hb hc
  apply Prod.ext
  · apply (mul_eq_zero.mp (show det3 a b c * m.1 = 0 from by
      unfold det3
      linear_combination
        (b.2.1*c.2.2-b.2.2*c.2.1)*ha +
        (c.2.1*a.2.2-c.2.2*a.2.1)*hb +
        (a.2.1*b.2.2-a.2.2*b.2.1)*hc)).resolve_left hd
  apply Prod.ext
  · apply (mul_eq_zero.mp (show det3 a b c * m.2.1 = 0 from by
      unfold det3
      linear_combination
        (b.2.2*c.1-b.1*c.2.2)*ha +
        (c.2.2*a.1-c.1*a.2.2)*hb +
        (a.2.2*b.1-a.1*b.2.2)*hc)).resolve_left hd
  · apply (mul_eq_zero.mp (show det3 a b c * m.2.2 = 0 from by
      unfold det3
      linear_combination
        (b.1*c.2.1-b.2.1*c.1)*ha +
        (c.1*a.2.1-c.2.1*a.1)*hb +
        (a.1*b.2.1-a.2.1*b.1)*hc)).resolve_left hd

def key (a b c m : Vec3) :=
  toLex (dot3 m a, toLex (dot3 m b, dot3 m c))

lemma shift (x y z v : Vec3) :
    dot3 (vecSub (x+y) z) v = dot3 x v + dot3 y v - dot3 z v := by
  simp [dot3, vecSub]
  ring

lemma uniqueTop (hd : det3 a b c ≠ 0) (x y z : Vec3)
    (h : key a b c z ≤ key a b c x)
    (k : key a b c (vecSub (x+y) z) ≤ key a b c y) : z = x := by
  simp only [key, Prod.Lex.toLex_le_toLex', shift] at h k
  have e : vecSub z x = (0,0,0) := by
    have sub (v : Vec3) : dot3 (vecSub z x) v = dot3 z v - dot3 x v := by
      unfold vecSub dot3
      dsimp
      ring
    apply separate hd <;> rw [sub] <;> omega
  simpa [vecSub, sub_eq_zero, Prod.ext_iff] using e

variable {D : IntDomain}

lemma mulZero (u : D.Carrier) : D.mul u D.zero = D.zero := by
  have h := D.mul_add u D.zero D.zero
  rw [D.zero_add] at h
  have e := congrArg (fun t => D.add t (D.neg (D.mul u D.zero))) h
  rw [D.add_assoc, D.add_neg, D.add_comm _ D.zero, D.zero_add] at e
  exact e.symm

lemma vanish (f : Vec3 → D.Carrier) (l : List Vec3)
    (h : ∀ t ∈ l, f t = D.zero) : sumList D f l = D.zero := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    rw [sumList, h t (by simp), D.zero_add]
    exact ih fun s hs => h s (by simp [hs])

lemma singleSum (f : Vec3 → D.Carrier) (x : Vec3) (l : List Vec3)
    (nd : NoDup l) (hx : x ∈ l) (h : ∀ t ∈ l, t ≠ x → f t = D.zero) :
    sumList D f l = f x := by
  induction l with
  | nil => simp at hx
  | cons t l ih =>
    rw [NoDup] at nd
    rw [sumList]
    by_cases e : t = x
    · subst t
      rw [vanish f l (fun s hs => h s (by simp [hs]) (by rintro rfl; exact nd.1 hs)),
        D.add_comm, D.zero_add]
    · rw [h t (by simp) e, D.zero_add]
      exact ih nd.2 ((List.mem_cons.mp hx).resolve_left (Ne.symm e))
        (fun s hs => h s (by simp [hs]))

lemma unitsConstant (hd : det3 a b c ≠ 0) (f g : MonoidAlgElem D a b c)
    (h : ∀ m, mulCoeff f g m = if m = (0,0,0) then D.one else D.zero) :
    (∀ m, m ≠ (0,0,0) → f.coeff m = D.zero) ∧
    D.mul (f.coeff (0,0,0)) (g.coeff (0,0,0)) = D.one := by
  have h0 : mulCoeff f g (0,0,0) = D.one := by simpa using h (0,0,0)
  have hf : f.supp.toFinset.Nonempty := by
    by_contra hn
    apply D.zero_ne_one
    rw [← h0]
    exact (vanish _ _ (fun t ht => False.elim (hn ⟨t, List.mem_toFinset.mpr ht⟩))).symm
  have hg : g.supp.toFinset.Nonempty := by
    by_contra hn
    apply D.zero_ne_one
    rw [← h0]
    symm
    unfold mulCoeff
    apply vanish
    intro t _
    rw [g.supp_zero _ (fun ht => hn ⟨_, List.mem_toFinset.mpr ht⟩), mulZero]
  obtain ⟨x,hx,mx⟩ := Finset.exists_max_image _ (key a b c) hf
  obtain ⟨y,hy,my⟩ := Finset.exists_max_image _ (key a b c) hg
  simp only [List.mem_toFinset] at hx hy mx my
  have top : mulCoeff f g (x+y) = D.mul (f.coeff x) (g.coeff y) := by
    unfold mulCoeff
    rw [singleSum _ x _ f.supp_nodup hx]
    · simp [vecSub]
    · intro z hz ne
      rw [g.supp_zero _ (fun hz' => ne (uniqueTop hd x y z (mx z hz) (my _ hz'))), mulZero]
  have xy : x + y = (0,0,0) := by
    by_contra ne
    rw [h, if_neg ne] at top
    exact (D.mul_eq_zero _ _ top.symm).elim (f.supp_nonzero x hx) (g.supp_nonzero y hy)
  have cx := f.supp_cone x hx
  have cy := g.supp_cone y hy
  unfold inDualCone at cx cy
  have eq (v : Vec3) : dot3 x v + dot3 y v = 0 := by
    calc
      _ = dot3 (x+y) v := by simp [dot3]; ring
      _ = 0 := by rw [xy]; simp [dot3]
  have ea := eq a
  have eb := eq b
  have ec := eq c
  have ex := separate hd x (by omega) (by omega) (by omega)
  have ey := separate hd y (by omega) (by omega) (by omega)
  constructor
  · intro m ne
    apply f.supp_zero
    intro hm
    have cm := f.supp_cone m hm
    unfold inDualCone at cm
    have le := mx m hm
    simp only [ex, key, Prod.Lex.toLex_le_toLex'] at le
    have dz (v : Vec3) : dot3 (0,0,0) v = 0 := by simp [dot3]
    simp only [dz] at le
    exact ne (separate hd m (by omega) (by omega) (by omega))
  · rw [xy, h0, ex, ey] at top
    exact top.symm

lemma cancel {G : AbGroup} {x y z : G.Carrier}
    (h : G.add x z = G.add y z) : x = y := by
  have e := congrArg (fun t => G.add t (G.neg z)) h
  simp only [G.add_assoc, G.add_neg, G.add_comm _ G.zero, G.zero_add] at e
  exact e

lemma injective {G H : AbGroup} (f : AbHom G H)
    (ker : ∀ x, f.toFun x = H.zero → x = G.zero)
    (x y : G.Carrier) (e : f.toFun x = f.toFun y) : x = y := by
  apply cancel (z := G.neg y)
  rw [G.add_neg]
  apply ker
  rw [f.map_add, e, ← f.map_add, G.add_neg, f.map_zero]

lemma transportZero {G H : AbGroup} (e : G = H) :
    cast (congrArg AbGroup.Carrier e) G.zero = H.zero := by
  cases e
  rfl

lemma advance (S : CoHomSS) (r : Nat)
    (out : ∀ x, (S.d r 2 (-2)).toFun x = (S.E r (2+r) (-2-r+1)).zero)
    (inc : ∀ y, (S.d r (2-r) (-2+r-1)).toFun y =
      (S.E r (2-r+r) (-2+r-1-r+1)).zero)
    (prev : AbIso (S.E 2 2 (-2)) (S.E r 2 (-2))) :
    AbIso (S.E 2 2 (-2)) (S.E (r+1) 2 (-2)) := by
  let f : AbHom (S.E r 2 (-2)) (S.E (r+1) 2 (-2)) :=
    ⟨fun x => S.proj r 2 (-2) ⟨x, out x⟩, S.proj_zero r 2 (-2),
      fun x y => S.proj_add r 2 (-2) x y (out x) (out y)⟩
  have inj := injective f (by
    intro x hx
    obtain ⟨y,hy⟩ := S.proj_ker r 2 (-2) x (out x) hx
    rw [inc] at hy
    exact hy.symm.trans (transportZero (by congr 1 <;> omega)))
  obtain ⟨g,gi,gs⟩ := prev
  refine ⟨⟨fun x => f.toFun (g.toFun x), by rw [g.map_zero, f.map_zero],
    fun x y => by rw [g.map_add, f.map_add]⟩, fun x y e => gi x y (inj _ _ e), ?_⟩
  intro z
  obtain ⟨x,hx,ex⟩ := S.proj_surj r 2 (-2) z
  obtain ⟨w,rfl⟩ := gs x
  exact ⟨w,ex⟩

end Toric

open Toric

theorem OMA.solution : type_of% @OMA.S_mo_468373.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b c hd
    refine ⟨?_, fun D f g => unitsConstant hd f g⟩
    intro m hm hn
    have neg (v : Vec3) : dot3 (vecNeg m) v = -dot3 m v := by
      simp [vecNeg, dot3]
      ring
    simp only [inDualCone, neg] at hm hn
    apply separate hd <;> omega
  · intro B X φ surj base x
    obtain ⟨y,rfl⟩ := surj x
    rw [φ.comm_d]
    have e := base ((B.d 2 0 (-1)).toFun y)
    rw [e]
    exact (φ.map 2 2 (-2)).map_zero
  · intro S strip
    constructor
    · intro d2 r hr
      induction r, hr using Nat.le_induction with
      | base => exact ⟨⟨id, rfl, fun _ _ => rfl⟩, fun _ _ e => e, fun x => ⟨x,rfl⟩⟩
      | succ r hr ih =>
        refine advance S r (fun x => strip r (2+r) (-2-r+1) (by omega) ((S.d r 2 (-2)).toFun x)) ?_ ih
        by_cases e : r = 2
        · subst r
          exact d2
        · intro y
          rw [strip r (2-r) _ (by omega) y, (S.d r _ _).map_zero]
    · intro h r hr
      induction r, hr using Nat.le_induction with
      | base => exact h
      | succ r hr ih =>
        intro z
        obtain ⟨x,hx,rfl⟩ := S.proj_surj r 3 (-3) z
        have e := ih x
        subst x
        exact S.proj_zero r 3 (-3)
