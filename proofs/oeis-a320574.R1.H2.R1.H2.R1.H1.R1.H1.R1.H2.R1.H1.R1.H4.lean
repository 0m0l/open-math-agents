import OMAReductions.R_oeis_a320574_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1

-- Credit: @huurou
-- The D4 normalization and several certificate-soundness lemmas are adapted
-- from @chenyangsu's merged proof proofs/oeis-a320574.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.lean
-- (commit 4a8958001e46ec01c28d3bbacac25bc3aa56a65e).
-- The compressed mask verifier from @huurou's n=16 and n=18 proofs
-- (PRs #324176 and #326531) is extended here to n=20, with new certificates.
-- Central symmetry excludes pairs whose rows and columns disagree on reversal.
-- The reduction defining this hypothesis is by @mathceo.

namespace Swap20

open Finset Equiv

/-! ### Part 1: Color set and D4 symmetry reductions -/

private def colors (n : ℕ) (τ : Equiv.Perm (Fin n)) : Finset ℤ :=
  (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2)).image
    (fun p => ((p.1 : ℤ) - p.2) ^ 2 + ((τ p.1 : ℤ) - τ p.2) ^ 2)

private def GoodSwap (n : ℕ) (σ : Equiv.Perm (Fin n)) (x y : Fin n) : Prop :=
  x ≠ y ∧
  (∀ i : Fin n, (i = x ∨ i = y) → ¬ (i.rev = x ∨ i.rev = y)) ∧
  4 ≤ (colors n (σ * Equiv.swap x y) \ colors n σ).card

private def HasGoodSwap (n : ℕ) (σ : Equiv.Perm (Fin n)) : Prop :=
  ∃ x y : Fin n, GoodSwap n σ x y

private def CentralSym (n : ℕ) (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ i : Fin n, (σ i.rev).val = n - 1 - (σ i).val

private lemma centralSym_of_eq {n : ℕ} {σ : Equiv.Perm (Fin n)}
    (h : Fin.revPerm * σ * Fin.revPerm = σ) : CentralSym n σ := by
  intro i
  have h1 := congrArg (fun τ : Equiv.Perm (Fin n) => (τ i.rev).val) h
  simp only [Equiv.Perm.mul_apply, Fin.revPerm_apply, Fin.rev_rev, Fin.val_rev] at h1
  omega

private lemma centralSym_rev_mul {n : ℕ} {σ : Equiv.Perm (Fin n)}
    (h : Fin.revPerm * σ * Fin.revPerm = σ) :
    Fin.revPerm * (Fin.revPerm * σ) * Fin.revPerm = Fin.revPerm * σ := by
  have hrr : (Fin.revPerm : Equiv.Perm (Fin n)) * Fin.revPerm = 1 := by
    ext i; simp
  calc Fin.revPerm * (Fin.revPerm * σ) * Fin.revPerm
      = (Fin.revPerm * Fin.revPerm) * (σ * Fin.revPerm) := by group
    _ = σ * Fin.revPerm := by rw [hrr, one_mul]
    _ = (Fin.revPerm * Fin.revPerm) * (σ * Fin.revPerm) := by rw [hrr, one_mul]
    _ = Fin.revPerm * (Fin.revPerm * σ * Fin.revPerm) := by group
    _ = Fin.revPerm * σ := by rw [h]

private lemma centralSym_inv {n : ℕ} {σ : Equiv.Perm (Fin n)}
    (h : Fin.revPerm * σ * Fin.revPerm = σ) :
    Fin.revPerm * σ⁻¹ * Fin.revPerm = σ⁻¹ := by
  have hrr : (Fin.revPerm : Equiv.Perm (Fin n)) * Fin.revPerm = 1 := by
    ext i; simp
  have hinv : (Fin.revPerm : Equiv.Perm (Fin n))⁻¹ = Fin.revPerm :=
    inv_eq_of_mul_eq_one_right hrr
  calc Fin.revPerm * σ⁻¹ * Fin.revPerm
      = Fin.revPerm⁻¹ * σ⁻¹ * Fin.revPerm⁻¹ := by rw [hinv]
    _ = (Fin.revPerm * σ * Fin.revPerm)⁻¹ := by group
    _ = σ⁻¹ := by rw [h]

private lemma colors_rev_mul (n : ℕ) (τ : Equiv.Perm (Fin n)) :
    colors n (Fin.revPerm * τ) = colors n τ := by
  ext d
  simp only [colors, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor <;> rintro ⟨p, hp, rfl⟩ <;> refine ⟨p, hp, ?_⟩
  · simp only [Equiv.Perm.mul_apply, Fin.revPerm_apply, Fin.val_rev]
    have h1 : (τ p.1).val < n := (τ p.1).isLt
    have h2 : (τ p.2).val < n := (τ p.2).isLt
    have hc1 : (((n - ((τ p.1).val + 1) : ℕ) : ℤ)) = (n : ℤ) - 1 - ((τ p.1).val : ℤ) := by omega
    have hc2 : (((n - ((τ p.2).val + 1) : ℕ) : ℤ)) = (n : ℤ) - 1 - ((τ p.2).val : ℤ) := by omega
    rw [hc1, hc2]
    ring
  · simp only [Equiv.Perm.mul_apply, Fin.revPerm_apply, Fin.val_rev]
    have h1 : (τ p.1).val < n := (τ p.1).isLt
    have h2 : (τ p.2).val < n := (τ p.2).isLt
    have hc1 : (((n - ((τ p.1).val + 1) : ℕ) : ℤ)) = (n : ℤ) - 1 - ((τ p.1).val : ℤ) := by omega
    have hc2 : (((n - ((τ p.2).val + 1) : ℕ) : ℤ)) = (n : ℤ) - 1 - ((τ p.2).val : ℤ) := by omega
    rw [hc1, hc2]
    ring

private lemma colors_inv (n : ℕ) (τ : Equiv.Perm (Fin n)) :
    colors n τ⁻¹ = colors n τ := by
  ext d
  simp only [colors, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨a, b⟩, hab, rfl⟩
    dsimp only at hab ⊢
    rcases lt_or_gt_of_ne (fun h => ne_of_lt hab (τ⁻¹.injective h)) with hlt | hgt
    · refine ⟨(τ⁻¹ a, τ⁻¹ b), hlt, ?_⟩
      simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply]
      ring
    · refine ⟨(τ⁻¹ b, τ⁻¹ a), hgt, ?_⟩
      simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply]
      ring
  · rintro ⟨⟨a, b⟩, hab, rfl⟩
    dsimp only at hab ⊢
    rcases lt_or_gt_of_ne (fun h => ne_of_lt hab (τ.injective h)) with hlt | hgt
    · refine ⟨(τ a, τ b), hlt, ?_⟩
      simp only [Equiv.Perm.inv_def, Equiv.symm_apply_apply]
      ring
    · refine ⟨(τ b, τ a), hgt, ?_⟩
      simp only [Equiv.Perm.inv_def, Equiv.symm_apply_apply]
      ring

private lemma hasGoodSwap_rev_mul {n : ℕ} {σ : Equiv.Perm (Fin n)}
    (h : HasGoodSwap n (Fin.revPerm * σ)) : HasGoodSwap n σ := by
  obtain ⟨x, y, hxy, hrev, hcard⟩ := h
  refine ⟨x, y, hxy, hrev, ?_⟩
  rw [mul_assoc, colors_rev_mul, colors_rev_mul] at hcard
  exact hcard

private lemma hasGoodSwap_inv {n : ℕ} {σ : Equiv.Perm (Fin n)}
    (hsym : Fin.revPerm * σ * Fin.revPerm = σ)
    (h : HasGoodSwap n σ⁻¹) : HasGoodSwap n σ := by
  obtain ⟨x, y, hxy, hrev, hcard⟩ := h
  refine ⟨σ⁻¹ x, σ⁻¹ y, fun heq => hxy (σ⁻¹.injective heq), ?_, ?_⟩
  · intro i hi hri
    have hcomm_sig : ∀ u : Fin n, (σ u).rev = σ u.rev := fun u => by
      have h1 := congrArg (fun τ : Equiv.Perm (Fin n) => τ u.rev) hsym
      simp only [Equiv.Perm.mul_apply, Fin.revPerm_apply, Fin.rev_rev] at h1
      exact h1
    have hsi : σ i = x ∨ σ i = y := by
      rcases hi with rfl | rfl <;> simp
    have hsri : (σ i).rev = x ∨ (σ i).rev = y := by
      rw [hcomm_sig]
      rcases hri with h1 | h1 <;> [left; right] <;> [rw [h1]; rw [h1]] <;> simp
    exact hrev (σ i) hsi hsri
  · have hswap : (σ * Equiv.swap (σ⁻¹ x) (σ⁻¹ y))⁻¹ = σ⁻¹ * Equiv.swap x y := by
      ext t
      simp only [mul_inv_rev, Equiv.swap_inv, Equiv.Perm.mul_apply]
      by_cases htx : t = x
      · subst htx; simp
      · by_cases hty : t = y
        · subst hty; simp
        · have h1 : σ⁻¹ t ≠ σ⁻¹ x := fun e => htx (σ⁻¹.injective e)
          have h2 : σ⁻¹ t ≠ σ⁻¹ y := fun e => hty (σ⁻¹.injective e)
          simp [Equiv.swap_apply_of_ne_of_ne, htx, hty, h1, h2]
    rw [← colors_inv n (σ * Equiv.swap (σ⁻¹ x) (σ⁻¹ y)), ← colors_inv n σ, hswap]
    exact hcard

private lemma wlog_d4 {n : ℕ} (hn : 2 ≤ n) (heven : Even n) (σ : Equiv.Perm (Fin n))
    (hsym : Fin.revPerm * σ * Fin.revPerm = σ)
    (hmain : ∀ τ : Equiv.Perm (Fin n), CentralSym n τ →
      (τ ⟨0, by omega⟩).val < n / 2 →
      (τ ⟨0, by omega⟩).val ≤ (τ⁻¹ ⟨0, by omega⟩).val →
      (τ⁻¹ ⟨0, by omega⟩).val ≤ n - 1 - (τ ⟨0, by omega⟩).val →
      HasGoodSwap n τ) : HasGoodSwap n σ := by
  let a := min (σ ⟨0, by omega⟩).val (n - 1 - (σ ⟨0, by omega⟩).val)
  let b := min (σ⁻¹ ⟨0, by omega⟩).val (n - 1 - (σ⁻¹ ⟨0, by omega⟩).val)
  suffices hstep : ∀ ρ : Equiv.Perm (Fin n), Fin.revPerm * ρ * Fin.revPerm = ρ →
      min (ρ ⟨0, by omega⟩).val (n - 1 - (ρ ⟨0, by omega⟩).val) ≤
      min (ρ⁻¹ ⟨0, by omega⟩).val (n - 1 - (ρ⁻¹ ⟨0, by omega⟩).val) →
      HasGoodSwap n ρ by
    by_cases hab : a ≤ b
    · exact hstep σ hsym hab
    · apply hasGoodSwap_inv hsym
      apply hstep σ⁻¹ (centralSym_inv hsym)
      simp only [inv_inv]
      dsimp only [a, b] at hab
      omega
  intro ρ hρsym hρle
  have hρ_inv_rev : ∀ u : Fin n, (((Fin.revPerm * ρ : Equiv.Perm (Fin n))⁻¹) u).val = n - 1 - (ρ⁻¹ u).val := by
    intro u
    have hinv : (Fin.revPerm : Equiv.Perm (Fin n))⁻¹ = Fin.revPerm :=
      inv_eq_of_mul_eq_one_right (by ext i; simp)
    have h1 : ((Fin.revPerm * ρ : Equiv.Perm (Fin n))⁻¹) u = ρ⁻¹ u.rev := by
      rw [mul_inv_rev, hinv, Equiv.Perm.mul_apply, Fin.revPerm_apply]
    rw [h1]
    exact centralSym_of_eq (centralSym_inv hρsym) u
  by_cases hlt : (ρ ⟨0, by omega⟩).val < n / 2
  · have hmin1 : min (ρ ⟨0, by omega⟩).val (n - 1 - (ρ ⟨0, by omega⟩).val) = (ρ ⟨0, by omega⟩).val := by
      obtain ⟨m, rfl⟩ := heven; omega
    rw [hmin1] at hρle
    have hleL := le_trans hρle (Nat.min_le_left _ _)
    have hleR := le_trans hρle (Nat.min_le_right _ _)
    have hlt1 := (ρ⁻¹ ⟨0, by omega⟩).isLt
    exact hmain ρ (centralSym_of_eq hρsym) hlt hleL (by omega)
  · apply hasGoodSwap_rev_mul
    let τ := Fin.revPerm * ρ
    have hτ0 : (τ ⟨0, by omega⟩).val = n - 1 - (ρ ⟨0, by omega⟩).val := by
      simp only [τ, Equiv.Perm.mul_apply, Fin.revPerm_apply, Fin.val_rev]; omega
    have hτ0_lt : (τ ⟨0, by omega⟩).val < n / 2 := by
      obtain ⟨m, rfl⟩ := heven; have := (ρ ⟨0, by omega⟩).isLt; omega
    have hτ_inv0 : (τ⁻¹ ⟨0, by omega⟩).val = n - 1 - (ρ⁻¹ ⟨0, by omega⟩).val := hρ_inv_rev ⟨0, by omega⟩
    have hmin1 : min (ρ ⟨0, by omega⟩).val (n - 1 - (ρ ⟨0, by omega⟩).val) = (τ ⟨0, by omega⟩).val := by
      obtain ⟨m, rfl⟩ := heven; have := (ρ ⟨0, by omega⟩).isLt; omega
    rw [hmin1] at hρle
    have hleL := le_trans hρle (Nat.min_le_left _ _)
    have hleR := le_trans hρle (Nat.min_le_right _ _)
    have hle1 := (ρ⁻¹ ⟨0, by omega⟩).isLt
    exact hmain τ (centralSym_of_eq (centralSym_rev_mul hρsym)) hτ0_lt (by omega) (by omega)

/-! ### Part 2: Pure Nat certificate verifier and soundness proof -/

private def absDiff (a b : Nat) : Nat :=
  if a ≤ b then b - a else a - b

private def sqDist (a b c d : Nat) : Nat :=
  absDiff a b * absDiff a b + absDiff c d * absDiff c d

private lemma sqDist_comm (a b c d : Nat) : sqDist a b c d = sqDist b a d c := by
  have habs : ∀ x y : Nat, absDiff x y = absDiff y x := fun x y => by
    unfold absDiff; split_ifs <;> omega
  unfold sqDist
  rw [habs a b, habs c d]

private lemma sqDist_cast_eq (a b c d : Nat) :
    (sqDist a b c d : ℤ) = ((a : ℤ) - b) ^ 2 + ((c : ℤ) - d) ^ 2 := by
  have hsq : ∀ x y : Nat, ((absDiff x y : Nat) : ℤ) * ((absDiff x y : Nat) : ℤ) = ((x : ℤ) - y) ^ 2 := by
    intro x y
    unfold absDiff
    split_ifs with h
    · have h1 : ((y - x : Nat) : ℤ) = (y : ℤ) - x := by omega
      rw [h1]; ring
    · have h1 : ((x - y : Nat) : ℤ) = (x : ℤ) - y := by omega
      rw [h1]; ring
  unfold sqDist
  push_cast
  rw [hsq a b, hsq c d]

private lemma absDiff_comm (a b : Nat) : absDiff a b = absDiff b a := by
  unfold absDiff
  split_ifs <;> omega

private lemma absDiff_lt {n a b : Nat} (ha : a < n) (hb : b < n) : absDiff a b < n := by
  unfold absDiff
  split_ifs <;> omega

-- Possible old legs: two fixed rooks, one fixed and one free, or two free rooks.


-- Each leg is stored in five bits and each distance in a 64-bit field.
private def factorTable20 : Array Nat := #[
  1967664532622740684510796968947063453343527811563156852687968203675459452381348940955971152137089606000029889314837227780832906848445306072457783107010011387661221696476856577788719669276597773388597596559925055015213404661427908773678902254390826319740928,
  2028149897698559802574529440614984712235932124694781270830158181321324837636981403728333070402771152126611347626711221924696882757089774156255540176156732882828498004896647854985810894483995218938278849797928178631562790764257629555163089524092498379538432,
  2996860822740975365313994807171536124184594952193453592638341621198936670712177674930591848070533904644597778829672152861455876588830317792080261211775699151292183467148061826832840942163552522334088456418694313612340101781309769821564050472261544365260932,
  4873797307749987372729193068616717689189516294059173818113357597199841231907377735939090736735050970918931496174500881431930367646398294311334723455022936719761238705797801975014354588103627513060111469174229276422700652608547015593604265428718430774624256,
  781258644039771842680862059254562060134373371273144221239015352017767696534871332100742712631689325128828357469024549921819822226645590486880825419734161372644946717193693980344390343920791406510080,
  491881285426466488759536648843159707514950019449012567988396210077933846586248383840002507874088434829982073620780920537919410479298402168212116617975149052672035818845036020190725372987197471465732,
  3117831552892613601441459750507378641969403578456702428923493199260122794989710845572119601968409753923738965077304898353278997959479373242300977569947324204455529571225319421466674008041576837820965804250589840422473321628587179790643731533899640933974016,
  2311423822417787162410745128228932641967807081572313314213964458167237056052587832363669356176754152529280546513652384696584168374912211614012005644063439982400959861824323142585197120855079187630432100789838934731274529196479142791579231994738825500515184410624,
  35292069647000232176938974929413424452000111520928417826631895734523099350537746308808400641397349597027622436969525005338979639702404413642264117840525970577019300824938165829896,
  5963478962944041171596123378509111618922987747821094976205593071512232857834662681581093626340747867124935770030175220553083561704227212034235801413780090726981227720994814937109709129346298273899464501406055494491400298251209856927300204741138077951459328,
  2270091358001836274829459327286669747805549377221279164974389507661619390266260200538898368353940262257379405456674025593579282424277086078842799912463937301196211955566870127606467706680979651890875944819445416477316057227014518128251647418319812648120708,
  37514564814395749691570484737234791989435789361831995544571127958929145383630433835107402853769100629486413180940322795814165900765427257927632874294273429463272384330523020511682756608,
  3388755334774283739784624006872103607186861523255584264794370761653864270356880035623839181355462607799280952352110100493332153921866238181828313552017063333425690256542477257027010736113979749510252400145170323921806230356691446238843115083886356904088719851520,
  5360587855309201702521422156200971586181945364019963009875197576725723755815240290443549883073468081909048890064039136394862958601814441567947882498952657766109969443437931045949403759960511555496241097344353984803113768271833671561696961875354542886641734005128,
  520788909179720717690467326434271232722033173696575642324370874667261604366517496528140506911098183949912475079922984888901756459536043831822238811772897651823375862939133684547424908379418190151680,
  858746570937627622295045801356581215714380111899628940263988944972816498908774551130998286403821602638037734487430469463554328966059665243266747723183159706192331359789588288247668475746471078275888185344,
  9777837298037884304490252373067396007825234744684159845296840874463638880417807076782292979863181649738058463575008468946392811338837417566776586480110169695913358757267063488941874067506517642484948437764856686030577476807481815911686416589336474332168192,
  44702744092650386590629286151612052774139675167902129157907670821286337362980337730095116529667197344662381972347236070937801534811753052406957703632736992223071644318558840832516,
  530424783764138793924003969707110169145353678637209489968285857575687380611175992607832476860588958882299972719934724009997824375879732197175152884883145933652841435155876570640496258199801680626060,
  10746548223080299867229717739623947419773897572182832167106027348661272452784903777130465888351585765608115488309432554335358268514163588461095049421414335501441833611212873453973549290186234147437270960987747659622542297942683984729072751671996430120124416,
  3359773013195890073696389637179063677539020830983200101491423671826622473787975951453592023645217411440024555750841332746045366031182757058075496771551720209899405550845989877969200939733687434002584196511566865978434345971711694757226685422030748408627720,
  5236709498204902081111587898624245242543942172848920326967674244258655601009374038482816677784096769326433800192538775380056668526158596241671262831764123617714943928305357549039912713515539221452877924321010030488301812306347621103005381155445308448047104,
  2565241947065891173412197268107444024248501275408084231031411788479746068698941149990224329749374824820748413489193550176991810370184788247361416738654879690041954689151774315005370662485393792261892123066876272019559694681540441734881412306770621653941795946496,
  39134213939774020017349918577745020793314378412443081906003979960016953656582938747778226639982425260524149907894241420594781792790182087280745079729810057136125875212136900924383690752,
  6205420423247317643851053265180796654492605000347592648776330293672525064420675326777365303768465682729647205346081600034010774208276036402587649465133904656749702630669572577752798385248799776586654994258747564962765160796864177129814864789168383336644608,
  1192196560477387545311216080778727246015698719594929149784960108593537408921041706803787873349886415770657753515837995322180559923680269944085585442579834456408501151635547039171396873069162400401158717964,
  73143644049844622128128121969169144414566950912106941922025523642660106469289839104760114769421137308908527703732245112392745752156833381866357654810584330542459311225840074502220808192,
  10867518953231938103357182682959789937558706198446081003390995694544814252080194172072498490762645749320408452534539653732721656749447588282976337643787188565216434522906986313197633555946306081623256211329468375460035493927991258704656139222605171336937472,
  9959293393265341658681449788071159784502447684079033099725407390727234508062614362522139023210972839971625977701564730593880671226922420158148473072729784536912162566789890644020758896457006837244825784965359319359680924322192823592787516368852345642024960,
  47733667698834279136631208576041468381800605398625003557369836601086076910248656896,
  12744455438240950110772380944404971502563627540311801228864092324776935037702069115429448224713288750207942128400000970431706975021201437998581538813626446772289799421566701940759195617100997919495018517681962977596292940908565760034007055182655710174380032,
  102219676285622319090933207917252026463999505532738043741762948578745679958728768446554406027403260549840800819001062259839204357758705821069907085534371631154590246074880163315712,
  6405902025920394386651880219492799927710326525567710153648496845212722087704358833294538690932394118261177281013190359830043683054769895073926006809523572965904,
  151786692871120731950936340765621960170274816,
  13713166363283365673511846310961522914512290367810473550672449360957606777683131098619302465004806805006840213799333635963223448836309444965474091819482368750203408885058882327129979380955624653037987464674181703921363409363039616398113436057759284297990144,
  0,
  2334140057534897451661604752304663341524050811079856011924384312964751276268792142259038488357155890755353626935541388096972618351487720675667070318753156632508339289756813071979284015946683144732672,
  0,
  134638755989110968997447636362423301545044382247528486870338677719178276636793769969318438966707930121396817060589286180507967623879861404344088997522354817221125173363047560904704,
  0,
  2633153290732620881900909856999049034374911185225822518557360579173682906449914163559160434066940145349543857348209419138973167290113567300633594075004282302679398580182650528758527944278137777422336,
  0,
  17467039333301389688342242833851886044522133051541914001621516822137731803248768364209644945432035793944618940829723243271695091756903594889861624052906486498028525117682369336445135690183598029504507371260590816907054900228070892672509016408961311546802176,
  0,
  0,
  213357044059428416591535878859718668582912]

private def unpackFactors : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | fuel+1, word =>
    if word == 0 then []
    else let pair := word % 1024
         (pair % 32, pair / 32) :: unpackFactors fuel (word / 1024)

private def factors20 (d : Nat) : List (Nat × Nat) :=
  let word := ((factorTable20[d / 16]?.getD 0) >>> (64*(d%16))) % (2^64)
  unpackFactors 6 word

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem factors20_complete : ∀ a b : Fin 20, a.val = 0 ∨ b.val = 0 ∨
    (a.val, b.val) ∈ factors20 (a.val*a.val+b.val*b.val) := by decide +kernel

-- Use row width 40: a cell (r,c) has bit index 40*r+c.
-- Include every fixed rook and every free-row/free-column combination.

private def allBits {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | x::xs => f x ||| allBits f xs

private lemma allBits_has {α : Type} (f : α → Nat) {xs : List α} {x : α} {k : Nat}
    (hx : x ∈ xs) (hk : (f x).testBit k = true) : (allBits f xs).testBit k = true := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with rfl | hmem
    · simp [allBits, hk]
    · simp [allBits, ih hmem]

private lemma oneBit {k : Nat} : (1 <<< k).testBit k = true := by simp

private def occupancy20 (fixed : List (Nat × Nat)) (fc fv : List Nat) : Nat :=
  let cols := allBits (fun c => 1 <<< c) fv
  allBits (fun t => 1 <<< (40*t.1+t.2)) fixed |||
  allBits (fun r => cols <<< (40*r)) fc

-- A row and a column sum must either both be 19, or both differ from 19.
-- For two occupied indices p and q=p+k, this is a condition on
-- the parity of k and on p+k/2, encoded in two small fixed masks.
private def midpoint (e : Nat) : Nat :=
  if e == 0 then 6359114106063703798370219984742410466332205126109989319225557147754704702203399726411277962562135973685197744935446293605063330339379278778951237672953324103206102062672660970524114300090367999528223262557574159102528425091672074878975
  else 6356009066917906295716842255317058808931673844108636707794382949190319313645091412118144353314507703300602631333265288736346151588374487600219148983608568562807715540630551700884181874561436202670817058259766319835859739807616382008831

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem midpoint_complete : ∀ e : Fin 2, ∀ w : Fin 780,
    (380 ≤ w.val ∧ w.val < 400 ↔ e.val = 1 ∧ w.val % 20 = 9) →
    (midpoint e.val).testBit w.val = true := by decide +kernel

private def maskPair (mask k : Nat) : Bool :=
  let both := (mask >>> k) &&& mask
  both != 0 && ((both &&& (midpoint (k%2) >>> (k/2))) != 0)

private def maskLegs (mask a b : Nat) : Bool :=
  maskPair mask (40*a+b) || maskPair mask (40*a-b)

private def rawMaskLegs (mask a b : Nat) : Bool :=
  ((mask >>> (40*a+b)) &&& mask != 0) || ((mask >>> (40*a-b)) &&& mask != 0)

private def notInPossible (n mask d : Nat) (central : Bool) : Bool :=
  if n == 20 then
    match central with
    | true => (factors20 d).all (fun t => !(maskLegs mask t.1 t.2))
    | false => (factors20 d).all (fun t => !(rawMaskLegs mask t.1 t.2))
  else false

private def lookupFixed : List (Nat × Nat) → Nat → Option Nat
  | [], _ => none
  | (c, v) :: rest, k => if c == k then some v else lookupFixed rest k

private lemma lookupFixed_mem {fixed : List (Nat × Nat)} {k v : Nat}
    (h : lookupFixed fixed k = some v) : (k, v) ∈ fixed := by
  induction fixed with
  | nil => simp [lookupFixed] at h
  | cons p rest ih =>
    rcases p with ⟨c, w⟩
    simp only [lookupFixed] at h
    by_cases hck : c == k
    · rw [if_pos hck] at h
      have hc : c = k := beq_iff_eq.mp hck
      have hw : w = v := Option.some.inj h
      subst hc; subst hw
      exact List.mem_cons.mpr (Or.inl rfl)
    · rw [if_neg hck] at h
      exact List.mem_cons_of_mem _ (ih h)

private def witnessValid (x y k : Nat) : Bool :=
  k/2 != x && k/2 != y

private def witnessDistance (x y vx vy k w : Nat) : Nat :=
  if k%2 == 0 then sqDist x (k/2) vy w else sqDist y (k/2) vx w

private def checkLeaf (n : Nat) (fixed : List (Nat × Nat)) (mask : Nat) (central : Bool)
    (x y k1 k2 k3 k4 : Nat) : Bool :=
  if x == y || x + y == n - 1 ||
      !(witnessValid x y k1 && witnessValid x y k2 &&
        witnessValid x y k3 && witnessValid x y k4) then false
  else
    match lookupFixed fixed x, lookupFixed fixed y,
          lookupFixed fixed (k1/2), lookupFixed fixed (k2/2),
          lookupFixed fixed (k3/2), lookupFixed fixed (k4/2) with
    | some vx, some vy, some w1, some w2, some w3, some w4 =>
      let d1 := witnessDistance x y vx vy k1 w1
      let d2 := witnessDistance x y vx vy k2 w2
      let d3 := witnessDistance x y vx vy k3 w3
      let d4 := witnessDistance x y vx vy k4 w4
      d1 < d2 && d2 < d3 && d3 < d4 &&
        notInPossible n mask d1 central &&
        notInPossible n mask d2 central &&
        notInPossible n mask d3 central &&
        notInPossible n mask d4 central
    | _, _, _, _, _, _ => false

private def checkPacked (n : Nat) (fixed : List (Nat × Nat)) (mask p : Nat) : Bool :=
  checkLeaf n fixed mask (p / 17179869184 != 0)
    (p % 32) (p / 32 % 32)
    (p / 1024 % 64) (p / 65536 % 64) (p / 4194304 % 64) (p / 268435456 % 64)

mutual
  private inductive Cert where
    | L (p : Nat)
    | X (p : Nat) (ch : CertList)
    | C (c : Nat) (ch : CertList)
    | V (v : Nat) (ch : CertList)

  private inductive CertList where
    | nil
    | cons (key : Nat) (val : Cert) (tail : CertList)
end

private def CertList.hasKey (k : Nat) : CertList → Bool
  | .nil => false
  | .cons k' _ tail => (k' == k) || tail.hasKey k

private def forbidCell (n key : Nat) : Nat :=
  let r := key / n
  let c := key % n
  (1 <<< (40*r+c)) ||| (1 <<< (40*(n-1-r)+(n-1-c)))

private def forbidden (n : Nat) : CertList → Nat
  | .nil => 0
  | .cons k _ tail => forbidCell n k ||| forbidden n tail

private def removeBits (mask excluded : Nat) : Nat := mask ^^^ (mask &&& excluded)

mutual
  private def checkCert (n v0 : Nat) (fixed : List (Nat × Nat)) (fc fv : List Nat) : Cert → Bool
    | .L p => checkPacked n fixed (occupancy20 fixed fc fv) p
    | .X p ch =>
      (n == 20) && checkCutList n v0 fixed fc fv ch &&
      checkPacked n fixed (removeBits (occupancy20 fixed fc fv) (forbidden n ch)) p
    | .C c ch =>
      (c < n) &&
      fc.any (fun x => x == c) &&
      fv.all (fun v => (c < v0 && (v == 0 || v == n - 1)) || ch.hasKey v) &&
      checkColList n v0 c fixed fc fv ch
    | .V v ch =>
      (v < n) &&
      fv.any (fun x => x == v) &&
      fc.all (fun c => (v == 0 && (c < v0 || n - 1 - v0 < c)) || ch.hasKey c) &&
      checkValList n v0 v fixed fc fv ch

  private def checkColList (n v0 c : Nat) (fixed : List (Nat × Nat)) (fc fv : List Nat) :
      CertList → Bool
    | .nil => true
    | .cons v sub tail =>
      let fc' := fc.filter (fun x => x != c && x != n - 1 - c)
      let fv' := fv.filter (fun x => x != v && x != n - 1 - v)
      checkCert n v0 ((c, v) :: (n - 1 - c, n - 1 - v) :: fixed) fc' fv' sub &&
      checkColList n v0 c fixed fc fv tail

  private def checkValList (n v0 v : Nat) (fixed : List (Nat × Nat)) (fc fv : List Nat) :
      CertList → Bool
    | .nil => true
    | .cons c sub tail =>
      let fc' := fc.filter (fun x => x != c && x != n - 1 - c)
      let fv' := fv.filter (fun x => x != v && x != n - 1 - v)
      checkCert n v0 ((c, v) :: (n - 1 - c, n - 1 - v) :: fixed) fc' fv' sub &&
      checkValList n v0 v fixed fc fv tail

  private def checkCutList (n v0 : Nat) (fixed : List (Nat × Nat)) (fc fv : List Nat) :
      CertList → Bool
    | .nil => true
    | .cons k sub tail =>
      let r := k / n
      let c := k % n
      let fc' := fc.filter (fun x => x != r && x != n - 1 - r)
      let fv' := fv.filter (fun x => x != c && x != n - 1 - c)
      (r < n) && checkCert n v0 ((r,c)::(n-1-r,n-1-c)::fixed) fc' fv' sub &&
        checkCutList n v0 fixed fc fv tail
end

private def Matches (n : Nat) (σ : Equiv.Perm (Fin n))
    (fixed : List (Nat × Nat)) (fc fv : List Nat) : Prop :=
  (∀ p ∈ fixed, ∃ h : p.1 < n, (σ ⟨p.1, h⟩).val = p.2) ∧
  (∀ i : Fin n, (∃ p ∈ fixed, p.1 = i.val) ∨ i.val ∈ fc) ∧
  (∀ i : Fin n, i.val ∈ fc → (σ i).val ∈ fv) ∧
  (∀ i : Fin n, (σ i).val ∈ fv → i.val ∈ fc)

private def RookMask (n : Nat) (σ : Equiv.Perm (Fin n)) (mask : Nat) : Prop :=
  ∀ i : Fin n, mask.testBit (40*i.val+(σ i).val) = true

private lemma occupancy_has_rook {n : Nat} {σ : Equiv.Perm (Fin n)}
    {fixed : List (Nat × Nat)} {fc fv : List Nat} (hm : Matches n σ fixed fc fv) :
    RookMask n σ (occupancy20 fixed fc fv) := by
  intro i
  simp only [occupancy20, Nat.testBit_or, Bool.or_eq_true]
  rcases hm.2.1 i with ⟨p,hp,hi⟩ | hi
  · left
    have hpv : p.2 = (σ i).val := by
      obtain ⟨h,he⟩ := hm.1 p hp
      rw [←he]
      exact congrArg (fun x => (σ x).val) (Fin.ext hi)
    apply allBits_has _ hp
    rw [show p.1 = i.val from hi,show p.2 = (σ i).val from hpv]
    exact oneBit
  · right
    have hcol := allBits_has (fun c => 1 <<< c) (hm.2.2.1 i hi) oneBit
    apply allBits_has _ hi
    rw [Nat.testBit_shiftLeft]
    simp [hcol]

private lemma bit_intersects {m p q k : Nat} (hp : m.testBit p = true) (hq : m.testBit q = true)
    (h : k+p = q) : (m >>> k) &&& m ≠ 0 := by
  intro hz
  have t := congrArg (fun z : Nat => z.testBit p) hz
  simp [Nat.testBit_and,Nat.testBit_shiftRight,h,hp,hq] at t

private lemma reversal_compatible {σ : Equiv.Perm (Fin 20)} (hsym : CentralSym 20 σ)
    (i j : Fin 20) : i.val+j.val = 19 ↔ (σ i).val+(σ j).val = 19 := by
  have hv := hsym i
  have hi := i.isLt
  have hj := j.isLt
  have hvi := (σ i).isLt
  have hvj := (σ j).isLt
  constructor
  · intro h
    have hjr : j = i.rev := Fin.ext (by simp only [Fin.val_rev]; omega)
    rw [hjr]
    omega
  · intro h
    have he : σ j = σ i.rev := Fin.ext (by omega)
    have hjr : j = i.rev := σ.injective he
    have hval := congrArg Fin.val hjr
    simp only [Fin.val_rev] at hval
    omega

private lemma maskPair_true {σ : Equiv.Perm (Fin 20)} {mask k : Nat}
    (hsym : CentralSym 20 σ) (hm : RookMask 20 σ mask)
    (i j : Fin 20)
    (hk : k+(40*i.val+(σ i).val) = 40*j.val+(σ j).val) :
    maskPair mask k = true := by
  let p := 40*i.val+(σ i).val
  let q := 40*j.val+(σ j).val
  let w := p + k/2
  have hk' : k+p=q := hk
  have hi := hm i
  have hj := hm j
  have hp : mask.testBit p = true := hi
  have hq : mask.testBit q = true := hj
  have hiBound := i.isLt
  have hjBound := j.isLt
  have hviBound := (σ i).isLt
  have hvjBound := (σ j).isLt
  have hsum : 2*w+k%2 = 40*(i.val+j.val)+((σ i).val+(σ j).val) := by
    dsimp [w,p,q] at *
    omega
  have hw : w < 780 := by omega
  have hrow : (380 ≤ w ∧ w < 400) ↔ i.val+j.val=19 := by omega
  have hcol : (k%2=1 ∧ w%20=9) ↔ (σ i).val+(σ j).val=19 := by omega
  have hc := hrow.trans ((reversal_compatible hsym i j).trans hcol.symm)
  have hmid : (midpoint (k%2)).testBit w = true :=
    midpoint_complete ⟨k%2, Nat.mod_lt _ (by decide)⟩ ⟨w,hw⟩ hc
  simp only [maskPair, Bool.and_eq_true, bne_iff_ne]
  refine ⟨bit_intersects hp hq hk', ?_⟩
  intro hz
  have t := congrArg (fun z : Nat => z.testBit p) hz
  have hw' : k/2+p = w := by omega
  simp [Nat.testBit_and, Nat.testBit_shiftRight, hk', hp, hq, hw', hmid] at t

private lemma maskLegs_true {σ : Equiv.Perm (Fin 20)}
    (hsym : CentralSym 20 σ)
    {mask : Nat} (hm : RookMask 20 σ mask)
    (i j : Fin 20) (hij : i.val < j.val) :
    maskLegs mask (absDiff i.val j.val)
      (absDiff (σ i).val (σ j).val) = true := by
  have hdx : absDiff i.val j.val = j.val-i.val := by simp [absDiff,le_of_lt hij]
  rw [hdx]
  simp only [maskLegs, Bool.or_eq_true]
  by_cases hy : (σ i).val ≤ (σ j).val
  · left
    apply maskPair_true hsym hm i j
    simp [absDiff,hy]
    omega
  · right
    apply maskPair_true hsym hm i j
    simp [absDiff,hy]
    have hiBound := (σ i).isLt
    have hjBound := (σ j).isLt
    omega

private lemma rawMaskLegs_true {σ : Equiv.Perm (Fin 20)}
    {mask : Nat} (hm : RookMask 20 σ mask)
    (i j : Fin 20) (hij : i.val < j.val) :
    rawMaskLegs mask (absDiff i.val j.val)
      (absDiff (σ i).val (σ j).val) = true := by
  have hi := hm i
  have hj := hm j
  have hdx : absDiff i.val j.val = j.val-i.val := by simp [absDiff,le_of_lt hij]
  rw [hdx]
  simp only [rawMaskLegs, Bool.or_eq_true, bne_iff_ne]
  by_cases hy : (σ i).val ≤ (σ j).val
  · left
    apply bit_intersects hi hj
    simp [absDiff,hy]
    omega
  · right
    apply bit_intersects hi hj
    simp [absDiff,hy]
    have hiBound := (σ i).isLt
    have hjBound := (σ j).isLt
    omega

private lemma notInPossible_sound {n : Nat} {σ : Equiv.Perm (Fin n)}
    {mask d : Nat} {central : Bool}
    (hsym : CentralSym n σ) (hm : RookMask n σ mask) (hcheck : notInPossible n mask d central = true) :
    (d : ℤ) ∉ colors n σ := by
  intro hmem
  simp only [colors, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
  rcases hmem with ⟨⟨i,j⟩,hij,hd⟩
  have hsq : sqDist i.val j.val (σ i).val (σ j).val = d := by
    have h1 := sqDist_cast_eq i.val j.val (σ i).val (σ j).val
    exact_mod_cast (h1.trans hd)
  let a := absDiff i.val j.val
  let b := absDiff (σ i).val (σ j).val
  have hai : i.val < j.val := hij
  have hsij : (σ i).val ≠ (σ j).val := fun he => (ne_of_lt hai) (congrArg Fin.val (σ.injective (Fin.ext he)))
  have ha0 : a ≠ 0 := by dsimp [a]; unfold absDiff; split_ifs <;> omega
  have hb0 : b ≠ 0 := by dsimp [b]; unfold absDiff; split_ifs <;> omega
  have hdist : a*a + b*b = d := hsq
  by_cases hn : n = 20
  · subst n
    have a_lt : a < 20 := absDiff_lt i.isLt j.isLt
    have b_lt : b < 20 := absDiff_lt (σ i).isLt (σ j).isLt
    have hmemb : (a,b) ∈ factors20 d := by
      rw [← hdist]
      exact (factors20_complete ⟨a,a_lt⟩ ⟨b,b_lt⟩).resolve_left ha0 |>.resolve_left hb0
    cases central with
    | false =>
      simp only [notInPossible, beq_self_eq_true, if_true] at hcheck
      have h := List.all_eq_true.mp hcheck (a,b) hmemb
      simp [a,b,rawMaskLegs_true hm i j hij] at h
    | true =>
      simp only [notInPossible, beq_self_eq_true, if_true] at hcheck
      have h := List.all_eq_true.mp hcheck (a,b) hmemb
      simp [a,b,maskLegs_true hsym hm i j hij] at h
  · simp [notInPossible, hn] at hcheck

private lemma color_mem_unordered {n : Nat} (τ : Equiv.Perm (Fin n))
    (u v : Fin n) (hne : u ≠ v) :
    (sqDist u.val v.val (τ u).val (τ v).val : ℤ) ∈ colors n τ := by
  simp only [colors, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨(u,v), h, (sqDist_cast_eq u.val v.val (τ u).val (τ v).val).symm⟩
  · rw [sqDist_comm]
    exact ⟨(v,u), h, (sqDist_cast_eq v.val u.val (τ v).val (τ u).val).symm⟩

private lemma witness_mem {n : Nat} (σ : Equiv.Perm (Fin n)) (x y t : Fin n)
    (k : Nat) (hk : k/2 = t.val) (htx : t ≠ x) (hty : t ≠ y) :
    (witnessDistance x.val y.val (σ x).val (σ y).val k (σ t).val : ℤ) ∈
      colors n (σ * Equiv.swap x y) := by
  by_cases hs : k%2 == 0
  · simpa [witnessDistance, hs, hk, Equiv.Perm.mul_apply,
      Equiv.swap_apply_of_ne_of_ne htx hty] using
        color_mem_unordered (σ * Equiv.swap x y) x t htx.symm
  · simpa [witnessDistance, hs, hk, Equiv.Perm.mul_apply,
      Equiv.swap_apply_of_ne_of_ne htx hty] using
        color_mem_unordered (σ * Equiv.swap x y) y t hty.symm

private lemma checkLeaf_sound {n : Nat} (heven : Even n) {σ : Equiv.Perm (Fin n)}
    (hsym : CentralSym n σ) {fixed : List (Nat × Nat)} {fc fv : List Nat}
    {x y k1 k2 k3 k4 : Nat} {central : Bool}
    (hm : Matches n σ fixed fc fv) {mask : Nat} (hmask : RookMask n σ mask)
    (hcheck : checkLeaf n fixed mask central x y k1 k2 k3 k4 = true) :
    HasGoodSwap n σ := by
  unfold checkLeaf at hcheck
  have hbad : ¬ ((x == y || x + y == n - 1 ||
      !(witnessValid x y k1 && witnessValid x y k2 &&
        witnessValid x y k3 && witnessValid x y k4)) = true) := by
    intro h; rw [if_pos h] at hcheck; simp at hcheck
  rw [if_neg hbad] at hcheck
  have hxne : x ≠ y := by intro h; apply hbad; simp [h]
  have hxrev : x + y ≠ n - 1 := by intro h; apply hbad; simp [h]
  have hk1x : k1/2 ≠ x := by intro h; apply hbad; simp [witnessValid, h]
  have hk1y : k1/2 ≠ y := by intro h; apply hbad; simp [witnessValid, h]
  have hk2x : k2/2 ≠ x := by intro h; apply hbad; simp [witnessValid, h]
  have hk2y : k2/2 ≠ y := by intro h; apply hbad; simp [witnessValid, h]
  have hk3x : k3/2 ≠ x := by intro h; apply hbad; simp [witnessValid, h]
  have hk3y : k3/2 ≠ y := by intro h; apply hbad; simp [witnessValid, h]
  have hk4x : k4/2 ≠ x := by intro h; apply hbad; simp [witnessValid, h]
  have hk4y : k4/2 ≠ y := by intro h; apply hbad; simp [witnessValid, h]
  cases hx : lookupFixed fixed x with
  | none => rw [hx] at hcheck; simp at hcheck
  | some vx =>
  rw [hx] at hcheck
  cases hy : lookupFixed fixed y with
  | none => rw [hy] at hcheck; simp at hcheck
  | some vy =>
  rw [hy] at hcheck
  cases hk1 : lookupFixed fixed (k1/2) with
  | none => rw [hk1] at hcheck; simp at hcheck
  | some w1 =>
  rw [hk1] at hcheck
  cases hk2 : lookupFixed fixed (k2/2) with
  | none => rw [hk2] at hcheck; simp at hcheck
  | some w2 =>
  rw [hk2] at hcheck
  cases hk3 : lookupFixed fixed (k3/2) with
  | none => rw [hk3] at hcheck; simp at hcheck
  | some w3 =>
  rw [hk3] at hcheck
  cases hk4 : lookupFixed fixed (k4/2) with
  | none => rw [hk4] at hcheck; simp at hcheck
  | some w4 =>
  rw [hk4] at hcheck
  dsimp only at hcheck
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcheck
  obtain ⟨⟨⟨⟨⟨⟨h12, h23⟩, h34⟩, hn1⟩, hn2⟩, hn3⟩, hn4⟩ := hcheck
  obtain ⟨hx_lt, hσx⟩ := hm.1 (x, vx) (lookupFixed_mem hx)
  obtain ⟨hy_lt, hσy⟩ := hm.1 (y, vy) (lookupFixed_mem hy)
  obtain ⟨hk1_lt, hσk1⟩ := hm.1 (k1/2, w1) (lookupFixed_mem hk1)
  obtain ⟨hk2_lt, hσk2⟩ := hm.1 (k2/2, w2) (lookupFixed_mem hk2)
  obtain ⟨hk3_lt, hσk3⟩ := hm.1 (k3/2, w3) (lookupFixed_mem hk3)
  obtain ⟨hk4_lt, hσk4⟩ := hm.1 (k4/2, w4) (lookupFixed_mem hk4)
  let xf : Fin n := ⟨x, hx_lt⟩
  let yf : Fin n := ⟨y, hy_lt⟩
  refine ⟨xf, yf, fun heq => hxne (congrArg Fin.val heq), ?_, ?_⟩
  · intro i hi hri
    obtain ⟨m, rfl⟩ := heven
    rcases hi with rfl | rfl <;> rcases hri with h2 | h2 <;>
      (have hv := congrArg Fin.val h2; simp only [Fin.val_rev, xf, yf] at hv; omega)
  · have hmem_col : ∀ (k w : Nat) (hk_lt : k/2 < n), k/2 ≠ x → k/2 ≠ y →
        (σ ⟨k/2, hk_lt⟩).val = w →
        (witnessDistance x y vx vy k w : ℤ) ∈ colors n (σ * Equiv.swap xf yf) := by
      intro k w hk_lt hkx hky hw
      have h := witness_mem σ xf yf ⟨k/2,hk_lt⟩ k rfl
        (fun h => hkx (congrArg Fin.val h)) (fun h => hky (congrArg Fin.val h))
      change (witnessDistance x y (σ ⟨x,hx_lt⟩).val (σ ⟨y,hy_lt⟩).val
        k (σ ⟨k/2,hk_lt⟩).val : ℤ) ∈ _ at h
      rwa [hσx,hσy,hw] at h
    let d1 : ℤ := (witnessDistance x y vx vy k1 w1 : ℤ)
    let d2 : ℤ := (witnessDistance x y vx vy k2 w2 : ℤ)
    let d3 : ℤ := (witnessDistance x y vx vy k3 w3 : ℤ)
    let d4 : ℤ := (witnessDistance x y vx vy k4 w4 : ℤ)
    have hsub : ({d1, d2, d3, d4} : Finset ℤ) ⊆ colors n (σ * Equiv.swap xf yf) \ colors n σ := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rw [Finset.mem_sdiff]
      rcases hz with rfl | rfl | rfl | rfl
      · exact ⟨hmem_col k1 w1 hk1_lt hk1x hk1y hσk1, notInPossible_sound hsym hmask hn1⟩
      · exact ⟨hmem_col k2 w2 hk2_lt hk2x hk2y hσk2, notInPossible_sound hsym hmask hn2⟩
      · exact ⟨hmem_col k3 w3 hk3_lt hk3x hk3y hσk3, notInPossible_sound hsym hmask hn3⟩
      · exact ⟨hmem_col k4 w4 hk4_lt hk4x hk4y hσk4, notInPossible_sound hsym hmask hn4⟩
    have hcard_le := Finset.card_le_card hsub
    have hne12 : d1 ≠ d2 := by dsimp [d1, d2]; omega
    have hne13 : d1 ≠ d3 := by dsimp [d1, d3]; omega
    have hne14 : d1 ≠ d4 := by dsimp [d1, d4]; omega
    have hne23 : d2 ≠ d3 := by dsimp [d2, d3]; omega
    have hne24 : d2 ≠ d4 := by dsimp [d2, d4]; omega
    have hne34 : d3 ≠ d4 := by dsimp [d3, d4]; omega
    have hcard4 : ({d1, d2, d3, d4} : Finset ℤ).card = 4 := by
      simp [hne12, hne13, hne14, hne23, hne24, hne34]
    omega

private lemma checkPacked_sound {n : Nat} (heven : Even n) {σ : Equiv.Perm (Fin n)}
    (hsym : CentralSym n σ) {fixed : List (Nat × Nat)} {fc fv : List Nat} {mask p : Nat}
    (hm : Matches n σ fixed fc fv) (hmask : RookMask n σ mask)
    (hcheck : checkPacked n fixed mask p = true) : HasGoodSwap n σ := by
  unfold checkPacked at hcheck
  exact checkLeaf_sound heven hsym hm hmask hcheck

private lemma removeBits_safe {n : Nat} {σ : Equiv.Perm (Fin n)} {mask excluded : Nat}
    (hm : RookMask n σ mask)
    (hx : ∀ i : Fin n, excluded.testBit (40*i.val+(σ i).val) = false) :
    RookMask n σ (removeBits mask excluded) := by
  intro i
  simp [removeBits, Nat.testBit_xor, Nat.testBit_and, hm i, hx i]

private lemma unused_bit {σ : Equiv.Perm (Fin 20)} {r c : Nat}
    (hr : r < 20) (hc : c < 20) (hne : (σ ⟨r, hr⟩).val ≠ c) (i : Fin 20) :
    (1 <<< (40*r+c)).testBit (40*i.val+(σ i).val) = false := by
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]
  apply decide_eq_false
  intro h
  have hi := i.isLt
  have hv := (σ i).isLt
  have hrowVal : i.val = r := by omega
  have hrow : i = ⟨r,hr⟩ := Fin.ext hrowVal
  have hcol : (σ i).val = c := by omega
  exact hne (hrow ▸ hcol)

private lemma forbidCell_safe {n : Nat} {σ : Equiv.Perm (Fin n)}
    (hn : n = 20) (hsym : CentralSym n σ) (k : Nat)
    (hr : k / n < n) (hne : (σ ⟨k/n,hr⟩).val ≠ k % n) :
    ∀ i : Fin n, (forbidCell n k).testBit (40*i.val+(σ i).val) = false := by
  subst n
  intro i
  let r := k / 20
  let c := k % 20
  have hc : c < 20 := Nat.mod_lt _ (by decide)
  have hr2 : 19-r < 20 := by omega
  have hc2 : 19-c < 20 := by omega
  have hrev : (⟨r, hr⟩ : Fin 20).rev = ⟨19-r,hr2⟩ := by ext; simp [Fin.val_rev]
  have hs := hsym ⟨r,hr⟩
  rw [hrev] at hs
  have hv := (σ ⟨r,hr⟩).isLt
  have hn2 : (σ ⟨19-r,hr2⟩).val ≠ 19-c := by
    change (σ ⟨19-r,hr2⟩).val = 20-1-(σ ⟨r,hr⟩).val at hs
    change (σ ⟨r,hr⟩).val ≠ c at hne
    omega
  change ((1 <<< (40*r+c)) ||| (1 <<< (40*(19-r)+(19-c)))).testBit _ = false
  rw [Nat.testBit_or, unused_bit (r := r) (c := c) hr hc hne i,
      unused_bit hr2 hc2 hn2 i] <;> rfl

private lemma matches_step {n : Nat} {σ : Equiv.Perm (Fin n)}
    (hsym : CentralSym n σ) {fixed : List (Nat × Nat)} {fc fv : List Nat}
    (hm : Matches n σ fixed fc fv) {c v : Nat} (hc : c < n) (hσc : (σ ⟨c, hc⟩).val = v) :
    Matches n σ ((c, v) :: (n - 1 - c, n - 1 - v) :: fixed)
      (fc.filter (fun x => x != c && x != n - 1 - c))
      (fv.filter (fun x => x != v && x != n - 1 - v)) := by
  have hc2 : n - 1 - c < n := by omega
  have hσc2 : (σ ⟨n - 1 - c, hc2⟩).val = n - 1 - v := by
    have hrev : (⟨c, hc⟩ : Fin n).rev = ⟨n - 1 - c, hc2⟩ := by ext; simp [Fin.val_rev]; omega
    rw [← hrev, hsym ⟨c, hc⟩, hσc]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact ⟨hc, hσc⟩
    · rcases List.mem_cons.mp hp' with rfl | hpf
      · exact ⟨hc2, hσc2⟩
      · exact hm.1 p hpf
  · intro i
    by_cases h1 : i.val = c
    · exact Or.inl ⟨(c, v), List.mem_cons.mpr (Or.inl rfl), h1.symm⟩
    · by_cases h2 : i.val = n - 1 - c
      · exact Or.inl ⟨(n - 1 - c, n - 1 - v), List.mem_cons_of_mem _ (List.mem_cons.mpr (Or.inl rfl)), h2.symm⟩
      · rcases hm.2.1 i with ⟨p, hpf, hpi⟩ | hifc
        · exact Or.inl ⟨p, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hpf), hpi⟩
        · exact Or.inr (List.mem_filter.mpr ⟨hifc, by simp [h1, h2]⟩)
  · intro i hi
    rw [List.mem_filter] at hi ⊢
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hi ⊢
    refine ⟨hm.2.2.1 i hi.1, ?_, ?_⟩
    · intro heq
      have : i = ⟨c, hc⟩ := σ.injective (Fin.ext (heq.trans hσc.symm))
      exact hi.2.1 (congrArg Fin.val this)
    · intro heq
      have : i = ⟨n - 1 - c, hc2⟩ := σ.injective (Fin.ext (heq.trans hσc2.symm))
      exact hi.2.2 (congrArg Fin.val this)
  · intro i hi
    rw [List.mem_filter] at hi ⊢
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hi ⊢
    refine ⟨hm.2.2.2 i hi.1, ?_, ?_⟩
    · intro heq
      have : i = ⟨c, hc⟩ := Fin.ext heq
      exact hi.2.1 (by rw [this, hσc])
    · intro heq
      have : i = ⟨n - 1 - c, hc2⟩ := Fin.ext heq
      exact hi.2.2 (by rw [this, hσc2])

mutual
  private lemma checkCert_sound (n v0 : Nat) (heven : Even n) (σ : Equiv.Perm (Fin n))
      (hsym : CentralSym n σ) (hn : 2 ≤ n)
      (hd4 : v0 ≤ (σ⁻¹ ⟨0, by omega⟩).val ∧ (σ⁻¹ ⟨0, by omega⟩).val ≤ n - 1 - v0)
      (fixed : List (Nat × Nat)) (fc fv : List Nat) (cert : Cert)
      (hm : Matches n σ fixed fc fv)
      (hcheck : checkCert n v0 fixed fc fv cert = true) :
      HasGoodSwap n σ := by
    cases cert with
    | L p =>
      exact checkPacked_sound heven hsym hm (occupancy_has_rook hm) hcheck
    | X p ch =>
      simp only [checkCert, Bool.and_eq_true, beq_iff_eq] at hcheck
      obtain ⟨⟨hne, hch⟩, hp⟩ := hcheck
      rcases checkCutList_sound n v0 heven σ hsym hn hd4 hne fixed fc fv ch hm hch with h | h
      · exact h
      · exact checkPacked_sound heven hsym hm (removeBits_safe (occupancy_has_rook hm) h) hp
    | C c ch =>
      simp only [checkCert, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
        List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at hcheck
      obtain ⟨⟨⟨hc, ⟨x, hmem_fc, hxc⟩⟩, hall⟩, hch⟩ := hcheck
      rw [hxc] at hmem_fc
      let v := (σ ⟨c, hc⟩).val
      have hv_mem : v ∈ fv := hm.2.2.1 ⟨c, hc⟩ hmem_fc
      have hnot_d4 : ¬ (c < v0 ∧ (v = 0 ∨ v = n - 1)) := by
        rintro ⟨hcv0, hv0 | hvn⟩
        · have heq : σ⁻¹ ⟨0, by omega⟩ = ⟨c, hc⟩ := by
            apply σ.injective
            change σ (σ.symm ⟨0, by omega⟩) = σ ⟨c, hc⟩
            rw [Equiv.apply_symm_apply]
            exact Fin.ext hv0.symm
          have : (σ⁻¹ ⟨0, by omega⟩).val = c := congrArg Fin.val heq
          omega
        · have hrev0 : (σ (⟨c, hc⟩ : Fin n).rev).val = 0 := by
            have h1 := hsym ⟨c, hc⟩
            change (σ (⟨c, hc⟩ : Fin n).rev).val = n - 1 - v at h1
            omega
          have heq : σ⁻¹ ⟨0, by omega⟩ = (⟨c, hc⟩ : Fin n).rev := by
            apply σ.injective
            change σ (σ.symm ⟨0, by omega⟩) = σ (⟨c, hc⟩ : Fin n).rev
            rw [Equiv.apply_symm_apply]
            exact Fin.ext hrev0.symm
          have : (σ⁻¹ ⟨0, by omega⟩).val = n - 1 - c := by
            simp only [heq, Fin.val_rev, Fin.val_mk]; omega
          omega
      have hkey : ch.hasKey v = true := (hall v hv_mem).resolve_left hnot_d4
      exact checkColList_sound n v0 heven σ hsym hn hd4 c fixed fc fv ch hm hch hkey rfl
    | V v ch =>
      simp only [checkCert, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
        List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at hcheck
      obtain ⟨⟨⟨hv, ⟨y, hmem_fv, hyv⟩⟩, hall⟩, hch⟩ := hcheck
      rw [hyv] at hmem_fv
      let cf := σ⁻¹ ⟨v, hv⟩
      have hσcf : (σ cf).val = v := by simp [cf]
      have hcfc : cf.val ∈ fc := hm.2.2.2 cf (by rw [hσcf]; exact hmem_fv)
      have hnot_d4 : ¬ (v = 0 ∧ (cf.val < v0 ∨ n - 1 - v0 < cf.val)) := by
        rintro ⟨hv0, hbad⟩
        have hcf0 : cf = σ⁻¹ ⟨0, by omega⟩ := by
          dsimp [cf]; congr 1; exact Fin.ext hv0
        rw [hcf0] at hbad
        omega
      have hkey : ch.hasKey cf.val = true := (hall cf.val hcfc).resolve_left hnot_d4
      exact checkValList_sound n v0 heven σ hsym hn hd4 v fixed fc fv ch hm hch cf.isLt hkey hσcf

  private lemma checkColList_sound (n v0 : Nat) (heven : Even n) (σ : Equiv.Perm (Fin n))
      (hsym : CentralSym n σ) (hn : 2 ≤ n)
      (hd4 : v0 ≤ (σ⁻¹ ⟨0, by omega⟩).val ∧ (σ⁻¹ ⟨0, by omega⟩).val ≤ n - 1 - v0)
      (c : Nat) (fixed : List (Nat × Nat)) (fc fv : List Nat) (ch : CertList)
      (hm : Matches n σ fixed fc fv)
      (hch : checkColList n v0 c fixed fc fv ch = true)
      {hc : c < n} {v : Nat} (hkey : ch.hasKey v = true) (hσc : (σ ⟨c, hc⟩).val = v) :
      HasGoodSwap n σ := by
    cases ch with
    | nil => simp [CertList.hasKey] at hkey
    | cons v' sub tail =>
      simp only [checkColList, Bool.and_eq_true] at hch
      simp only [CertList.hasKey, Bool.or_eq_true, beq_iff_eq] at hkey
      rcases hkey with rfl | htail
      · exact checkCert_sound n v0 heven σ hsym hn hd4 _ _ _ sub
          (matches_step hsym hm hc hσc) hch.1
      · exact checkColList_sound n v0 heven σ hsym hn hd4 c fixed fc fv tail
          hm hch.2 htail hσc

  private lemma checkValList_sound (n v0 : Nat) (heven : Even n) (σ : Equiv.Perm (Fin n))
      (hsym : CentralSym n σ) (hn : 2 ≤ n)
      (hd4 : v0 ≤ (σ⁻¹ ⟨0, by omega⟩).val ∧ (σ⁻¹ ⟨0, by omega⟩).val ≤ n - 1 - v0)
      (v : Nat) (fixed : List (Nat × Nat)) (fc fv : List Nat) (ch : CertList)
      (hm : Matches n σ fixed fc fv)
      (hch : checkValList n v0 v fixed fc fv ch = true)
      {c : Nat} (hc : c < n) (hkey : ch.hasKey c = true) (hσc : (σ ⟨c, hc⟩).val = v) :
      HasGoodSwap n σ := by
    cases ch with
    | nil => simp [CertList.hasKey] at hkey
    | cons c' sub tail =>
      simp only [checkValList, Bool.and_eq_true] at hch
      simp only [CertList.hasKey, Bool.or_eq_true, beq_iff_eq] at hkey
      rcases hkey with rfl | htail
      · exact checkCert_sound n v0 heven σ hsym hn hd4 _ _ _ sub
          (matches_step hsym hm hc hσc) hch.1
      · exact checkValList_sound n v0 heven σ hsym hn hd4 v fixed fc fv tail
          hm hch.2 hc htail hσc

  private lemma checkCutList_sound (n v0 : Nat) (heven : Even n) (σ : Equiv.Perm (Fin n))
      (hsym : CentralSym n σ) (hn : 2 ≤ n)
      (hd4 : v0 ≤ (σ⁻¹ ⟨0, by omega⟩).val ∧ (σ⁻¹ ⟨0, by omega⟩).val ≤ n - 1 - v0)
      (hne : n = 20) (fixed : List (Nat × Nat)) (fc fv : List Nat) (ch : CertList)
      (hm : Matches n σ fixed fc fv)
      (hch : checkCutList n v0 fixed fc fv ch = true) :
      HasGoodSwap n σ ∨ (∀ i : Fin n, (forbidden n ch).testBit (40*i.val+(σ i).val) = false) := by
    cases ch with
    | nil => right; simp [forbidden]
    | cons k sub tail =>
      simp only [checkCutList, Bool.and_eq_true, decide_eq_true_eq] at hch
      obtain ⟨⟨hr, hsub⟩, htail⟩ := hch
      by_cases hσ : (σ ⟨k/n,hr⟩).val = k % n
      · left
        exact checkCert_sound n v0 heven σ hsym hn hd4 _ _ _ sub
          (matches_step hsym hm hr hσ) hsub
      · rcases checkCutList_sound n v0 heven σ hsym hn hd4 hne fixed fc fv tail hm htail with h | h
        · exact Or.inl h
        · right
          intro i
          simp [forbidden, Nat.testBit_or, forbidCell_safe hne hsym k hr hσ i, h i]
end

private lemma matches_init {n v0 : Nat} (hn : 2 ≤ n) {σ : Equiv.Perm (Fin n)}
    (hsym : CentralSym n σ) (h0 : (σ ⟨0, by omega⟩).val = v0) :
    Matches n σ [(0, v0), (n - 1, n - 1 - v0)]
      ((List.range n).filter (fun x => x != 0 && x != n - 1))
      ((List.range n).filter (fun x => x != v0 && x != n - 1 - v0)) := by
  have hm0 : Matches n σ [] (List.range n) (List.range n) := by
    refine ⟨fun _ h => by simp at h, fun i => Or.inr (List.mem_range.mpr i.isLt),
      fun i _ => List.mem_range.mpr (σ i).isLt, fun i _ => List.mem_range.mpr i.isLt⟩
  simpa using matches_step hsym hm0 (c := 0) (v := v0) (by omega) h0

private lemma solve_v0 (n v0 : Nat) (heven : Even n) (hn : 2 ≤ n) (cert : Cert)
    (hcert : checkCert n v0 [(0, v0), (n - 1, n - 1 - v0)]
      ((List.range n).filter (fun x => x != 0 && x != n - 1))
      ((List.range n).filter (fun x => x != v0 && x != n - 1 - v0)) cert = true)
    (σ : Equiv.Perm (Fin n)) (hsym : CentralSym n σ)
    (h0 : (σ ⟨0, by omega⟩).val = v0)
    (hd4 : v0 ≤ (σ⁻¹ ⟨0, by omega⟩).val ∧ (σ⁻¹ ⟨0, by omega⟩).val ≤ n - 1 - v0) :
    HasGoodSwap n σ :=
  checkCert_sound n v0 heven σ hsym hn hd4 _ _ _ cert (matches_init hn hsym h0) hcert

/-! ### Part 3: Compressed certificates for n = 20 -/

-- A postorder word carries a two-bit tag and a nine-bit child key. The
-- remainder stores ten five-bit leaf coordinates and/or a child count.
private def takeCerts : Nat → List (Nat × Cert) → CertList × List (Nat × Cert)
  | 0, stk => (.nil, stk)
  | _+1, [] => (.nil, [])
  | n+1, (k,c)::stk =>
    let (ch, rest) := takeCerts n stk
    (.cons k c ch, rest)

private def decodeWord (stk : List (Nat × Cert)) (w : Nat) : List (Nat × Cert) :=
  let tag := w % 4
  let key := w / 4 % 512
  let data := w / 2048
  if tag == 0 then (key, .L data)::stk
  else
    let (ch, rest) := takeCerts (data % 512) stk
    let p := data / 512
    (key, if tag == 1 then .C p ch else if tag == 2 then .V p ch else .X p ch)::rest

private def decode (words : List Nat) : Cert :=
  ((words.foldl decodeWord []).head?).map Prod.snd |>.getD (.L 0)

private lemma checkedC {n v0 c : Nat} {fixed : List (Nat × Nat)} {fc fv : List Nat} {ch : CertList}
    (cover : ((c < n) && fc.any (fun x => x == c) &&
      fv.all (fun v => (c < v0 && (v == 0 || v == n - 1)) || ch.hasKey v)) = true)
    (checked : checkColList n v0 c fixed fc fv ch = true) :
    checkCert n v0 fixed fc fv (.C c ch) = true := by
  simp only [checkCert, Bool.and_eq_true] at cover ⊢
  exact ⟨cover, checked⟩

private lemma checkedV {n v0 v : Nat} {fixed : List (Nat × Nat)} {fc fv : List Nat} {ch : CertList}
    (cover : ((v < n) && fv.any (fun x => x == v) &&
      fc.all (fun c => (v == 0 && (c < v0 || n - 1 - v0 < c)) || ch.hasKey c)) = true)
    (checked : checkValList n v0 v fixed fc fv ch = true) :
    checkCert n v0 fixed fc fv (.V v ch) = true := by
  simp only [checkCert, Bool.and_eq_true] at cover ⊢
  exact ⟨cover, checked⟩

private lemma checkedCCons {n v0 c v : Nat} {fixed : List (Nat × Nat)} {fc fv : List Nat}
    {sub : Cert} {tail : CertList}
    (head : checkCert n v0 ((c,v)::(n-1-c,n-1-v)::fixed)
      (fc.filter (fun x => x != c && x != n-1-c))
      (fv.filter (fun x => x != v && x != n-1-v)) sub = true)
    (rest : checkColList n v0 c fixed fc fv tail = true) :
    checkColList n v0 c fixed fc fv (.cons v sub tail) = true := by
  simp only [checkColList, Bool.and_eq_true]
  exact ⟨head,rest⟩

private lemma checkedVCons {n v0 c v : Nat} {fixed : List (Nat × Nat)} {fc fv : List Nat}
    {sub : Cert} {tail : CertList}
    (head : checkCert n v0 ((c,v)::(n-1-c,n-1-v)::fixed)
      (fc.filter (fun x => x != c && x != n-1-c))
      (fv.filter (fun x => x != v && x != n-1-v)) sub = true)
    (rest : checkValList n v0 v fixed fc fv tail = true) :
    checkValList n v0 v fixed fc fv (.cons c sub tail) = true := by
  simp only [checkValList, Bool.and_eq_true]
  exact ⟨head,rest⟩

private lemma checkedX {n v0 p : Nat} {fixed : List (Nat × Nat)} {fc fv : List Nat} {ch : CertList}
    (hn : (n == 20) = true)
    (checked : checkCutList n v0 fixed fc fv ch = true)
    (leaf : checkPacked n fixed (removeBits (occupancy20 fixed fc fv) (forbidden n ch)) p = true) :
    checkCert n v0 fixed fc fv (.X p ch) = true := by
  simp only [checkCert, Bool.and_eq_true]
  exact ⟨⟨hn, checked⟩, leaf⟩

private lemma checkedXCons {n v0 k : Nat} {fixed : List (Nat × Nat)} {fc fv : List Nat}
    {sub : Cert} {tail : CertList}
    (hr : k / n < n)
    (head : checkCert n v0 ((k/n,k%n)::(n-1-k/n,n-1-k%n)::fixed)
      (fc.filter (fun x => x != k/n && x != n-1-k/n))
      (fv.filter (fun x => x != k%n && x != n-1-k%n)) sub = true)
    (rest : checkCutList n v0 fixed fc fv tail = true) :
    checkCutList n v0 fixed fc fv (.cons k sub tail) = true := by
  simp only [checkCutList, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨hr,head⟩,rest⟩

private def c0_0_1 : Cert :=
  decode [21205271511108, 21205271511104, 21205271511100, 21205271511096, 21763480485940, 21205271511088, 21205271511084, 21763480485928, 21763480485924, 21771936202784,
  21771936202780, 21763478128708, 21762878275648, 21761462698632, 11142626996652095, 56945283236628, 11142899727075387, 21763159359956, 11142762288121907, 21759311020340,
  11142762288121903, 21763480223784, 21763480223780, 21763480223776, 21763480223772, 21763480223764, 21771935940624, 21771935940620, 21230638137760, 21771936072020,
  29157084528381963, 2125849, 21230638202900, 21230638202896, 21205271052300, 21205271052296, 6324225]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h0_0_1 : checkCert 20 0 [(1, 1), (18, 18), (0, 0), (19, 19)] [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17] [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17] c0_0_1 = true := rfl

private def c0_0_38 : Cert :=
  decode [21771925389636, 11147231168038915]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h0_0_38 : checkCert 20 0 [(1, 2), (18, 17), (0, 0), (19, 19)] [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17] [1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18] c0_0_38 = true := rfl

private def c0_0_40 : Cert :=
  decode [21205250081252, 21770585309668, 21230369505444, 11147158153597179, 11147231168040963]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h0_0_40 : checkCert 20 0 [(1, 3), (18, 16), (0, 0), (19, 19)] [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17] [1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18] c0_0_40 = true := rfl

private def c0_0_45 : Cert :=
  decode [21205241823876, 21770593698276, 28884477686057291, 21737710420200, 21771667439780, 11147231168045059]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h0_0_45 : checkCert 20 0 [(1, 4), (18, 15), (0, 0), (19, 19)] [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17] [1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18] c0_0_45 = true := rfl

private def c0_0_51 : Cert :=
  decode [21230619263384, 11147212914428699, 21230619263768, 21771740840248, 21771399004404, 56956293349560, 29161079921713563, 29161629677522947]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h0_0_51 : checkCert 20 0 [(1, 5), (18, 14), (0, 0), (19, 19)] [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17] [1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18] c0_0_51 = true := rfl

private def c0_0_59 : Cert :=
  decode [21203480478184, 11147208619461243, 21203480478328, 21771935940796, 29160942482756075, 21771740840248, 21729120420084, 29161629677527043]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h0_0_59 : checkCert 20 0 [(1, 6), (18, 13), (0, 0), (19, 19)] [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17] [1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18] c0_0_59 = true := rfl

private def c0_0_67 : Cert :=
  decode [21230583742936, 21771745034632, 21711940550980, 56956284960960, 29160805043806779, 21201517674968, 29161629677522947]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h0_0_67 : checkCert 20 0 [(1, 7), (18, 12), (0, 0), (19, 19)] [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17] [1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18] c0_0_67 = true := rfl

private def c0_0_74 : Cert :=
  decode [21754863092024, 21771935940804, 29160667604849291, 21771667439792, 11111980324620683, 21711940550980, 21754863092360, 11147200029526331, 29161629677527043]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h0_0_74 : checkCert 20 0 [(1, 8), (18, 11), (0, 0), (19, 19)] [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17] [1, 2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 16, 17, 18] c0_0_74 = true := rfl

private def c0_0_83 : Cert :=
  decode [21737446178884, 21769727574744, 11147200029526083, 21769731769048, 11147202177009727, 21771663245492, 11103184265152571, 21205221179444, 21769744351960, 11147208619460659,
  21769220063960, 11147210766944303, 21771900223528, 21769790488612, 21230608973856, 21230613102620, 21230617231384, 21230602486488, 11107718542657559, 21229964886032,
  21230233255948, 21230365310984, 1081346]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h0_0_83 : checkCert 20 0 [(1, 9), (18, 10), (0, 0), (19, 19)] [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17] [1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17, 18] c0_0_83 = true := rfl

private def c0_0_106 : Cert :=
  decode [20938511941700, 21771203969812, 11147200029526083, 21230579745556, 11147202177009727, 56955047641304, 10857070056179771, 21230588330036, 21769618916116, 11147208619460659,
  21230596522772, 11145857852246063, 21769522053160, 21228488818724, 21230608973856, 21230613102620, 21230617231384, 21694362222772, 10869535896766487, 21229964886032,
  21230233255948, 21230365310984, 1081346]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h0_0_106 : checkCert 20 0 [(1, 10), (18, 9), (0, 0), (19, 19)] [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17] [1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17, 18] c0_0_106 = true := rfl

private def c0_0_129 : Cert :=
  decode [21737446178884, 21746239471788, 11120776384088131, 21771610882224, 11111980324620351, 20990521114680, 21754850706116, 11141183854086199, 21752747328196, 11046076098283571,
  21591547248684, 21230598619332, 11137269259831339, 21634591883972, 11072464377350183, 21643086856224, 21230613102620, 21230596260548, 11098852656416795, 21229696516116,
  21229964886032, 21230233255948, 21230365310984, 1081346]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h0_0_129 : checkCert 20 0 [(1, 11), (18, 8), (0, 0), (19, 19)] [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17] [1, 2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 16, 17, 18] c0_0_129 = true := rfl

private def c0_0_153 : Cert :=
  decode [21737446178884, 21745971036332, 11120776384088131, 21745975230640, 11111980324620351, 20990521114680, 56413397647928, 10753472357992503, 21753015762992, 21202142429376,
  11137406665230383, 21608458682564, 11137269259831339, 21625638551748, 10868986275170343, 21230608973856, 21229025558556, 21677178159288, 10869398491367451, 21229696516116,
  21229964886032, 21230233255948, 21230365310984, 1081346]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h0_0_153 : checkCert 20 0 [(1, 12), (18, 7), (0, 0), (19, 19)] [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17] [1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18] c0_0_153 = true := rfl

private def c0_0_177 : Cert :=
  decode [21737446178884, 21771740840000, 21771745034300, 21746300289204, 11103184265152571, 21771753422900, 56955995553980, 11137544070629427, 21771797463232, 11137406665230383,
  21769519956008, 21626041204772, 21643221073952, 21660400943132, 21677580812312, 21694760681492, 21711940550672, 21729120419852, 21746300289032, 1081346]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h0_0_177 : checkCert 20 0 [(1, 13), (18, 6), (0, 0), (19, 19)] [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17] [1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18] c0_0_177 = true := rfl

private def c0_0_197 : Cert :=
  decode [56937924592084, 11063738077547291, 21754846184056, 21660136702516, 21754829406520, 21728856178932, 56106169794744, 28724440158181847, 29152903377723395]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h0_0_197 : checkCert 20 0 [(1, 14), (18, 5), (0, 0), (19, 19)] [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17] [1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18] c0_0_197 = true := rfl

private def c0_0_206 : Cert :=
  decode [21737446178884, 21720266375740, 29152903444826179, 56938131947580, 20990521114680, 21227549556788, 21754443530428, 10306313280030771, 56226372256016, 11138483393398831,
  21752337989828, 10306038469232683, 21752606425284, 10868986275170343, 21229803405640, 10710866282416163, 21229159776284, 21229428146200, 21229696516116, 21229820182544,
  21230233255948, 21230365310984, 1081346]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h0_0_206 : checkCert 20 0 [(1, 15), (18, 4), (0, 0), (19, 19)] [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17] [1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18] c0_0_206 = true := rfl

private def c0_0_229 : Cert :=
  decode [21737446178884, 21754024099904, 21754474987696, 11137956286826559, 20990521114680, 21227549556788, 21754040877364, 11136924320270387, 21754447724736, 10306175874631727,
  21754049265972, 11137199198177323, 21754053460276, 11137336637130791, 21752874860736, 10869123680569379, 21229159776284, 21229428146200, 21229696516116, 21229964886032,
  21728854081548, 21746027659272, 1081346]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h0_0_229 : checkCert 20 0 [(1, 16), (18, 3), (0, 0), (19, 19)] [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17] [1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18] c0_0_229 = true := rfl

private def c0_0_252 : Cert :=
  decode [21754355449924, 21754087014464, 21751000006716, 20918050095160, 21751536877620, 21751805313072, 21752073748524, 21752342183976, 21752610619428, 21752879054880,
  21753147490332, 21753415925784, 21753684361236, 20921791414288, 21230164049932, 21746033950728, 1081346]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h0_0_252 : checkCert 20 0 [(1, 17), (18, 2), (0, 0), (19, 19)] [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17] [1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18] c0_0_252 = true := rfl

private def c0_0_269 : Cert :=
  decode [21226135879748, 21226207182912, 21226207182908, 20126699683896, 20131323904052, 21226207182896, 21226207182892, 21771732975656, 20918855402180, 21754357547212,
  10703028739903527, 21226207117344, 21226207117340, 21226207117336, 20126699749396, 21226207117328, 21226207117324, 21226135814152, 9469953]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h0_0_269 : checkCert 20 0 [(1, 18), (18, 1), (0, 0), (19, 19)] [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17] [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17] c0_0_269 = true := rfl

private def c0_0 : Cert :=
  .C 1 (.cons 1 c0_0_1 (.cons 2 c0_0_38 (.cons 3 c0_0_40 (.cons 4 c0_0_45 (.cons 5 c0_0_51 (.cons 6 c0_0_59 (.cons 7 c0_0_67 (.cons 8 c0_0_74 (.cons 9 c0_0_83 (.cons 10 c0_0_106
  (.cons 11 c0_0_129 (.cons 12 c0_0_153 (.cons 13 c0_0_177 (.cons 14 c0_0_197 (.cons 15 c0_0_206 (.cons 16 c0_0_229 (.cons 17 c0_0_252 (.cons 18 c0_0_269 .nil))))))))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h0_0 : checkCert 20 0 [(0, 0), (19, 19)] [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18] [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18] c0_0 = true := by
  apply checkedC (by rfl)
  exact (checkedCCons h0_0_1 (checkedCCons h0_0_38 (checkedCCons h0_0_40 (checkedCCons h0_0_45 (checkedCCons h0_0_51 (checkedCCons h0_0_59 (checkedCCons h0_0_67 (checkedCCons h0_0_74
  (checkedCCons h0_0_83 (checkedCCons h0_0_106 (checkedCCons h0_0_129 (checkedCCons h0_0_153 (checkedCCons h0_0_177 (checkedCCons h0_0_197 (checkedCCons h0_0_206 (checkedCCons
  h0_0_229 (checkedCCons h0_0_252 (checkedCCons h0_0_269 (by rfl)))))))))))))))))))

private def c1_1 : Cert :=
  decode [21230365245508, 21205007534144, 20680609497396, 10857062640650303, 21228484100824, 10588473136252987, 20681148465204, 20681148465200, 20681148465540, 10588608427722799,
  21230304428340, 10857062640650283, 20681148465188, 20681148465184, 20681148465180, 20681148465176, 20681148465172, 20681148465168, 20681148467212, 21230365245448, 2129921]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h1_1 : checkCert 20 1 [(1, 0), (18, 19), (0, 1), (19, 18)] [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17] [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17] c1_1 = true := rfl

private def c1_2 : Cert :=
  decode [19555862773828, 21230501625920, 21187552346760, 21230447100372, 10012604961394751, 21230501625912, 21230501625908, 21230501625904, 21230501625900, 21230501625896,
  21230501625892, 21230501625888, 21230501625884, 21230501625880, 21230501625876, 19572509966352, 19538552881164, 21230503723016, 1081345]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h1_2 : checkCert 20 1 [(2, 0), (17, 19), (0, 1), (19, 18)] [1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18] [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17] c1_2 = true := rfl

private def c1_3 : Cert :=
  decode [21170244227240, 21728986202212, 10839502197100547]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h1_3 : checkCert 20 1 [(3, 0), (16, 19), (0, 1), (19, 18)] [1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18] [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17] c1_3 = true := rfl

private def c1_4 : Cert :=
  decode [56414200529068, 21152655474836, 21711806333036, 21230759510104, 10830703990153219]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h1_4 : checkCert 20 1 [(4, 0), (15, 19), (0, 1), (19, 18)] [1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18] [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17] c1_4 = true := rfl

private def c1_5 : Cert :=
  decode [21230096941304, 21770860036200, 29161077807780019, 21694360125616, 10821913299388535, 28836304292679683]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h1_5 : checkCert 20 1 [(5, 0), (14, 19), (0, 1), (19, 18)] [1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18] [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17] c1_5 = true := rfl

private def c1_6 : Cert :=
  decode [21677178159228, 28827162488342711, 21117758996624, 21677178159284, 10813117239920767, 21771917000796, 28827506085732355]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h1_6 : checkCert 20 1 [(6, 0), (13, 19), (0, 1), (19, 18)] [1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18] [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17] c1_6 = true := rfl

private def c1_7 : Cert :=
  decode [21753143296144, 21771935875164, 28818364281393339, 21102189805700, 28818707878776835]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h1_7 : checkCert 20 1 [(7, 0), (12, 19), (0, 1), (19, 18)] [1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18] [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17] c1_7 = true := rfl

private def c1_8 : Cert :=
  decode [56954426884456, 29095500066064527, 28809566074439871, 20052074299780, 56104013922652, 21709929382216, 28725246538291343, 21771908612192, 28809909671827459]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h1_8 : checkCert 20 1 [(8, 0), (11, 19), (0, 1), (19, 18)] [1, 2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 16, 17, 18] [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17] c1_8 = true := rfl

private def c1_9 : Cert :=
  decode [21752606425284, 11137316236036167, 21752606425280, 10786729061517379, 21752606425284, 11137337710872639, 21769788457152, 10786729061517371, 21626041204788, 21626041204784,
  21067830198316, 21625640648896, 10786526124312619, 21746302386348, 11146131757074787, 21153295106376, 21718211166516, 21769790554320, 29161629677527079, 21769790488608,
  21769788391452, 21771904417816, 21771904417812, 21771935875088, 21771935875084, 21230637875208, 1081345]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h1_9 : checkCert 20 1 [(9, 0), (10, 19), (0, 1), (19, 18)] [1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17, 18] [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17] c1_9 = true := rfl

private def c1_10 : Cert :=
  decode [21752337989824, 11137248590301255, 21769520021700, 10777933002049603, 21752337989828, 11137200271919167, 21608454488256, 10266435481766279, 21230365311148,
  11145994318121315, 21054952047240, 21735151829216, 11063732708839727, 21230063386872, 19967653773520, 28792107099498555, 21608861335604, 21769519956016, 21049979306172,
  11145994217457711, 21202415321476, 46493996745408, 21718079045940, 21735160283356, 23804940291938659, 21729122517240, 21769520021712, 28792313257926699, 21769522053156,
  21771900223520, 21769519955996, 21771900223512, 21771900223508, 21771935875088, 21771935875084, 21230637875208, 1081345]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h1_10 : checkCert 20 1 [(10, 0), (9, 19), (0, 1), (19, 18)] [1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17, 18] [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17] c1_10 = true := rfl

private def c1_11 : Cert :=
  decode [21752075845700, 21752702894268, 10232577315047491, 21229562298776, 11137061759223871, 21754850377916, 10232577315047483, 21771627593916, 10232577315047479, 21769251520560,
  21745494982964, 10848281378687167, 6353500292253743, 21769251586236, 6353500292253739, 21720266375476, 10857077471709223, 21771896029216, 21769251520540, 21771896029208,
  21771935875092, 21771935875088, 21771935875084, 21230637875208, 1081345]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h1_11 : checkCert 20 1 [(11, 0), (8, 19), (0, 1), (19, 18)] [1, 2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 16, 17, 18] [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17] c1_11 = true := rfl

private def c1_12 : Cert :=
  decode [21754846183492, 21752967135416, 10241373374515267, 21754443530424, 10241373374515263, 21754443530424, 10241373374515259, 13508691820596, 21746300289208, 6916450212120627,
  21768978956476, 11145719339550767, 21768983150776, 6929438193223723, 21201987305780, 11147208619460647, 21768983085088, 21768983085084, 21771891834904, 21771935875092,
  21771935875088, 21771935875084, 21230637875208, 1081345]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h1_12 : checkCert 20 1 [(12, 0), (7, 19), (0, 1), (19, 18)] [1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18] [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17] c1_12 = true := rfl

private def c1_13 : Cert :=
  decode [21754841989188, 20995621322816, 21754439336116, 10250169433983039, 14608203382840, 21746300289204, 7479400131987511, 21746252054708, 7479400131987507, 21742944846004,
  7492388113090607, 21201597300776, 21201597300772, 21768714649632, 21201597300764, 21771935875096, 21771935875092, 21771935875088, 21771935875084, 21230637875208, 1081345]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h1_13 : checkCert 20 1 [(13, 0), (6, 19), (0, 1), (19, 18)] [1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18] [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17] c1_13 = true := rfl

private def c1_14 : Cert :=
  decode [50917714231488, 21771615076528, 26068637030814487, 21753552240788, 21754837860496, 21771935875164, 26069599103490263, 20986628800640, 21201339417364, 15732813660372,
  10855108329869431, 21201456857196, 28759555676579843]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h1_14 : checkCert 20 1 [(14, 0), (5, 19), (0, 1), (19, 18)] [1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18] [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17] c1_14 = true := rfl

private def c1_15 : Cert :=
  decode [21754833600580, 21753759858752, 21745226547372, 8605299971721279, 16807226507676, 29126347594926139, 21771745034292, 21771745034288, 21746243666092, 8618287952824367,
  21230365311148, 8618287952824363, 20972890423844, 11147202177009703, 21746243666092, 8618287952824355, 21763155099676, 21771745034264, 21771745034260, 21771935875088,
  21771935875084, 21230637875208, 1081345]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h1_15 : checkCert 20 1 [(15, 0), (4, 19), (0, 1), (19, 18)] [1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18] [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17] c1_15 = true := rfl

private def c1_16 : Cert :=
  decode [21754089111620, 21720247370136, 11120775243237443, 21720201232872, 11136374564456511, 21745494982824, 9181237872691259, 21771740839988, 21771740839984, 21746239471784,
  9181237872691247, 21746105254056, 9181237872691243, 21771203969652, 11147200029526055, 17932105220644, 11147200029526051, 21771740839964, 21771740839960, 21763150905364,
  21771740839952, 21771935875084, 21230637875208, 1081345]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h1_16 : checkCert 20 1 [(16, 0), (3, 19), (0, 1), (19, 18)] [1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18] [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17] c1_16 = true := rfl

private def c1_17 : Cert :=
  decode [21737446113348, 21737433530676, 11129569188776003, 21737446113688, 11129571336259647, 21753954959688, 10720555695081531, 21737710355000, 11147163522304055, 21685906571732,
  11129707701471283, 21229830668616, 10720555695081519, 21229830668616, 10720555695081515, 21229830668616, 10720555695081511, 21771935875860, 11147025009608739, 21668726702628,
  11147231168038943, 21686040789460, 11147231168038939, 21771935875640, 11147160301078551, 21720400527668, 11147231168038931, 21763480224152, 11142762254567439, 21230637875208,
  1081345]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h1_17 : checkCert 20 1 [(17, 0), (2, 19), (0, 1), (19, 18)] [1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18] [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17] c1_17 = true := rfl

private def c1_18 : Cert :=
  decode [20130859909188, 20130859909184, 20130591473972, 10307000273471551, 20130323038596, 10307000273471547, 20130054603220, 10307000273471543, 20129786167844, 10307000273471539,
  20129517732468, 10307000273471535, 20129249297092, 10307000273471531, 20130591473972, 11147163555858471, 20128712426200, 10307270856411171, 20130591473972, 11147163555858463,
  20130591473972, 11147163555858459, 21771803820520, 10307270856411159, 20130591473972, 10711582468212755, 20921059508236, 20130994126856, 2129921]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h1_18 : checkCert 20 1 [(18, 0), (1, 19), (0, 1), (19, 18)] [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17] [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17] c1_18 = true := rfl

private def c2_2 : Cert :=
  decode [20130994126920, 21745364959556, 11133970456512579, 21186350547428, 29148367892252735, 21746019271048, 28152211969148987, 16806691733896, 21188088955216, 21153729085764,
  18318179970324535, 16798632378760, 28152211969148979, 56930668183596, 16798632378760, 28165199950252075, 56930137604132, 21746296095192, 11134105747982371, 56930668183580,
  21746296095512, 11134105747982363, 21746296094740, 21746296094736, 21230503657484, 21188086661124, 1081345]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_2 : checkCert 20 2 [(2, 0), (17, 19), (0, 2), (19, 17)] [1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18] [1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18] c2_2 = true := rfl

private def c2_3 : Cert :=
  decode [21771390681268, 28853282264844615, 21169696866628, 21230224736348, 28853563551649971, 20130725691544, 21728847790300, 28851427308734611, 21230098907228, 21213852403796,
  28853900706590723]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_3 : checkCert 20 2 [(3, 0), (16, 19), (0, 2), (19, 17)] [1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18] [1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18] c2_3 = true := rfl

private def c2_4 : Cert :=
  decode [20130994127020, 10306794115041355, 21745364959396, 29152423415121987, 21746015076824, 29152903377717423, 29130775706208319, 20920583455512, 56104961835192,
  28884140531126331, 21228478005972, 28884140531124279, 21188059594936, 10869118177643143, 21188059595396, 11116512488196283, 28884140531126323, 21230589837944, 56372450558124,
  29130912071421999, 21119361089808, 10813107509135847, 21711498052296, 17304901517956, 29130703765508283, 28884140531126315, 21153729282452, 21711802139268, 29130706986731707,
  28884478759800871, 21230589837944, 21188088955052, 29130912071421987, 21205231076120, 29161629677520927, 21745356570788, 28871490778695707, 21771923292644, 29161629677520919,
  56955368439824, 21230491074724, 10870079075911695, 21205270724612, 1081345]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_4 : checkCert 20 2 [(4, 0), (15, 19), (0, 2), (19, 17)] [1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18] [1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18] c2_4 = true := rfl

private def c2_5 : Cert :=
  decode [16832574783616, 8618395327007115, 56320906756288, 56938318594236, 28836304259123339, 21771935875172, 28835685817391439, 56955230093500, 28845100352145735, 17932105220224,
  9181345246873915, 21230629486684, 10838752725305591, 21694228004992, 27714713211111659, 52016026222984, 56320906756428, 56338086625604, 20130188820632, 56320906887660,
  28194126453278863, 21136125788652, 10821710363232355, 21205270724692, 28836309661399235, 56370982621348, 20131338059928, 21133462405832, 21134267712132, 21720264147256,
  21728854081780, 21746033951032, 28884001951320243, 29121979613194379, 56956307964004, 21205270724692, 28836304292700163]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_5 : checkCert 20 2 [(5, 0), (14, 19), (0, 2), (19, 17)] [1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18] [1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18] c2_5 = true := rfl

private def c2_6 : Cert :=
  decode [20131342254152, 56939258118324, 29152148537215043, 56303076901044, 21744819699876, 29152147463475263, 21116282602184, 21677308182748, 10301078922857095, 21151990677828,
  29113183520167995, 21117087908484, 21771531190836, 10812773642537143, 21677308182932, 29147748343220399, 29113319885379639, 56302533738832, 19006060888296, 56303320170720,
  21186344255660, 21744828088484, 28827515749410867, 21116551037720, 17932105220408, 21746300289428, 10812773642537143, 29113319885379631, 56302533738832, 21151990677828,
  19006060888296, 21677438206264, 29113250092157155, 56370697470124, 21744819699876, 28827312812208171, 21152655409476, 10812636203583747, 21118685938000, 28827175373244599,
  29113320959119399, 21118929470232, 17932105220408, 21118698520756, 29160942482757667, 21118937596548, 29161629677520927, 56956169552052, 29160942482753563, 21151990677828,
  29160942482753559, 56956152774836, 21771663245476, 29161551294369811, 56415009964044, 21205270724612, 1081345]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_6 : checkCert 20 2 [(6, 0), (13, 19), (0, 2), (19, 17)] [1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18] [1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18] c2_6 = true := rfl

private def c2_7 : Cert :=
  decode [20128175554632, 19004370583672, 27695501822396487, 17932105220216, 9179726044203075, 16829640868036, 26632809942616127, 21100988137804, 21230365311148, 21101732626552,
  8053826204473403, 56413527408900, 21771484987512, 396802773749971, 21101736820864, 21771797463224, 11090125282871423, 21771935875180, 28816852452909111, 56285848862916,
  21099102797960, 21099102797952, 25224464638679087, 21735965589624, 27673511824722143, 56954693222592, 21099371233416, 21203218006116, 28817264870432811, 21660401008760,
  22036851539839195, 56283988689084, 21099639668860, 21101753598064, 21203222200420, 28817402275833895, 21752872763532, 21770054729848, 21771935875168, 27648749257890003,
  21099908104320, 21771935875180, 21770325262440, 28817539647676451, 56414850646192, 21100444975248, 21100444975232, 21100444975224, 21230637875292, 10803416022394907,
  21134523695436, 21230350631084, 21203798786540, 29161552368109671, 10820885728466967, 21151705661636, 28845096057178131, 56355274817548, 56370445881352, 21205270724612, 1081346]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_7 : checkCert 20 2 [(7, 0), (12, 19), (0, 2), (19, 17)] [1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18] [1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18] c2_7 = true := rfl

private def c2_8 : Cert :=
  decode [20128443990088, 56268683739324, 29151873659308099, 56938727538876, 29151872585566271, 56939123900604, 21744289120420, 29151872585568315, 21153699856708, 56268683739324,
  29095727699333175, 21153699856708, 21083002962484, 28732681126676699, 28809703513395251, 21084552823256, 21729118322932, 28809580033083583, 29160667604848687, 18902721954424,
  21082996671028, 28809715324555483, 21744282828964, 28809703513395243, 18903170744952, 56894286790988, 29095656832372955, 28809703513393191, 21084552823256, 56268975243452,
  29160667604848675, 56954424721624, 28809703513393183, 21153332855108, 56387355279548, 29160667604848667, 56387332210708, 56956169552060, 29161546999400467, 56415009964044,
  21205270724612, 1081345]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_8 : checkCert 20 2 [(8, 0), (11, 19), (0, 2), (19, 17)] [1, 2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 16, 17, 18] [1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18] c2_8 = true := rfl

private def c2_9 : Cert :=
  decode [20128706134208, 10305882508232779, 21754321895640, 10786506729851447, 21754466599088, 10784837128423979, 20071359643960, 56105471443120, 10786486395871299, 21753550143960,
  21753684361620, 56938861756608, 29151735146616895, 21737444016196, 21720264147008, 16807184564284, 20037000036844, 29152216182949947, 21064206319668, 19999828148272,
  21064743190572, 21065548496928, 21099608211484, 21753415925784, 21135576596736, 11107581103704087, 21153695662096, 21728854081548, 21746033950728, 1077306, 21065548432004,
  21067373019608, 21133999538580, 21170875465972, 21737678897384, 21728713572596, 29152693998061763, 29161544851927095, 21737678897220, 17932063277120, 16832551714876,
  15707673002476, 26055305620097083, 21067377213492, 21769784197340, 10786506897623091, 21064743190572, 21065548496928, 21099639799836, 21116819669016, 21133999538196,
  21153695662096, 21170875465740, 21746268831752, 1077298, 21099639800372, 21066354065824, 25492355666676267, 21067373019608, 21067412603284, 29160530165899311, 21067360436292,
  21067364630592, 21769775874256, 10786506998286399, 21067373019192, 21067377213492, 21737410527452, 10786506897623091, 21067385602092, 21065548496928, 21099639799836,
  21116819669016, 21133999538196, 21153695662096, 21170875465740, 21746296094728, 1077290, 21116819669476, 21067373019608, 21133999538580, 21152647020868, 10838199949592835,
  56947445399744, 29160531239643175, 21099639800372, 21067377213992, 21067373019608, 21133999538580, 29160530165899299, 21202664489432, 21136113467796, 16830173544840,
  56956276572352, 29160530165899295, 21202662785416, 21153332855108, 21771390615796, 21771931681000, 29161629677527067, 56956307963924, 17929685107000, 21771390615796,
  29161629677522963, 56415009964044, 21205270724612, 1081345]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_9 : checkCert 20 2 [(9, 0), (10, 19), (0, 2), (19, 17)] [1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17, 18] [1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18] c2_9 = true := rfl

private def c2_10 : Cert :=
  decode [21230099038464, 11147161408374983, 10306017799702603, 20000132369016, 19964698888676, 20071363838264, 21230365311460, 29152677891934387, 10777690336403523, 21754355450568,
  29152697219287239, 29151597707659327, 21047563387592, 21082191561348, 21049937363656, 21082187367044, 29152697219289287, 29151597707663419, 21082191430276, 17932067471672,
  19966043095752, 21050253902468, 29161490091086023, 21743745958052, 29161542704439351, 21737674702916, 17932067471424, 16832555909180, 15705166905836, 26055443025496123,
  21050197409844, 19004198944984, 10777708657117235, 21047563386924, 21082191560736, 21099371429916, 21116551299096, 21133731168276, 21153691467792, 21170871271436, 21746264637448,
  1077298, 21050201604728, 21116551299556, 56234351395012, 29160392726943791, 21050180632644, 17929953542208, 16830441979964, 15570271797740, 25986173792946235, 21050197409844,
  18900616413400, 10777708657117235, 21050205798444, 21082191560736, 21099371429916, 21116551299096, 21133731168276, 21153691467792, 21170871271436, 21746264637448, 1077290,
  21050180632644, 21050184826944, 21770996416720, 8617168040101951, 21050239353104, 21771803820240, 10775990737309755, 21050197409844, 21050201604144, 21769515761884,
  10776334234028079, 21082191560736, 21099371429916, 21116551299096, 21133731168276, 21153691467792, 21726561894412, 21187514204168, 1077286, 21202404508280, 21118929469924,
  56386818539716, 29160392726943779, 56386818539716, 29161611423909919, 17929953542456, 56386818539716, 21746296094884, 29161542704437275, 56956307963924, 56386818539716,
  29161542704433171, 56415009964044, 21205270724612, 1081345]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_10 : checkCert 20 2 [(10, 0), (9, 19), (0, 2), (19, 17)] [1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17, 18] [1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18] c2_10 = true := rfl

private def c2_11 : Cert :=
  decode [20129249296456, 19003967930504, 27682926361577543, 21771935875176, 9180275800016963, 16832857899112, 8617325880150079, 21685336211756, 21771925389412, 28884066442940751,
  21230365311148, 21771935875176, 7980777400703035, 54102441066716, 56414737399984, 20017580607632, 21771935875176, 21230637875292, 25432134722267191, 21230088552704, 12305698324600,
  28782893354455383, 56956027011404, 21746296094848, 10846697611595959, 19983489304720, 19985324245484, 29152903377717391, 21771935875176, 21771935875168, 21230637875292,
  24315122210060339, 21230099038324, 28852303213627651, 56414198563148, 18883436609652, 24357797040754907, 12406630187356, 29161562031786111, 12271338717532, 24367831189555315,
  28782071941963819, 56954156351676, 21230099038324, 28852576984240387, 56414198563148, 18885546344568, 24357659601801435, 21771799560416, 11146131656411263, 21771797463264,
  11146131656411251, 21771935875180, 28782209380919335, 56414716494080, 10847249512794295, 56283481178248, 56414982898004, 28783535317846147, 28782484266162207, 21118950178932,
  28834710893365667, 56121600573704, 29143352477747423, 21753415925896, 21117851271584, 24367802164971643, 25404314245668891, 21229830668404, 10821273349261647, 21230350631084,
  21136549413356, 24367800017487991, 10821891824556055, 21153729216628, 10830687884019731, 56355274817548, 21746033950856, 10846700832819211, 21205270724612, 1081346]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_11 : checkCert 20 2 [(11, 0), (8, 19), (0, 2), (19, 17)] [1, 2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 16, 17, 18] [1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18] c2_11 = true := rfl

private def c2_12 : Cert :=
  decode [20129517731912, 54087005966404, 21200911466596, 9180413238970435, 21771935875172, 8552523413588031, 15604635730260, 29143406164838623, 21230365311148, 21771935875172,
  26003878587668539, 21753954893968, 24886868256491859, 21771935875172, 9677530034342115, 56414737399984, 21230365311148, 20000937543824, 21771935875172, 21230637875292,
  6872469713467447, 21752744837260, 21204283621492, 21771935875168, 28852164768045323, 13506401730688, 21771935875180, 28861097226277063, 20000400672912, 55184774856840,
  21150642733396, 24929681564240003, 21771935875172, 21230637875292, 25057345213052975, 21771935875172, 27691516327626975, 21771933778032, 28861234665228479, 21771935875172,
  24860386628999211, 20935739507180, 54084724457812, 29143146319319263, 56369867391164, 13508509565268, 24929406686333051, 28799387035506727, 21771669602432, 21771908612204,
  21771935875172, 24938060105914555, 21116014297580, 29152903377717391, 55183969550472, 21083802304852, 24929269247379587, 21771935875168, 18407492546471971, 56414737399984,
  19999058495632, 21230501626032, 10811399253002371, 21117893214624, 24930752084838523, 21230637875292, 10811376912050203, 21230637875292, 28734378678946015, 21230350631084,
  21136549413356, 24930749937354875, 28834571273377815, 21153729216632, 10830685736536083, 56355274817548, 21746296094820, 24838384853714955, 21205270724612, 1081346]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_12 : checkCert 20 2 [(12, 0), (7, 19), (0, 2), (19, 17)] [1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18] [1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18] c2_12 = true := rfl

private def c2_13 : Cert :=
  decode [20129786167368, 18919947632760, 27700793358420039, 17932369461344, 9124269426477123, 16720658170076, 26632797057714239, 21667652960476, 28884047115585871, 21230365311148,
  21771935875168, 7444215726348347, 14504721580152, 10828830612654423, 21771531190392, 10846422798698679, 20995755540624, 56939264409740, 21771935875168, 21230637875292,
  25441022116900915, 56182770041028, 56180322666912, 25492630410365067, 21201603461240, 25728665780230191, 56414154522960, 21771935875180, 25483697952133339, 21771753422960,
  28861231477557439, 21047026712700, 21771935875184, 21771935875168, 25423334434940971, 56414154522960, 21771887640688, 25483560513179867, 56369861165244, 14605385072764,
  14605385072752, 28799247449071655, 21136098721916, 28834431787600291, 49775395602652, 21081386451080, 14608023355512, 25452680946130979, 21186025947316, 21098566320256,
  21101737214072, 18412094636431391, 21135291646284, 21230350631084, 49792382533756, 10821887529588759, 21153729216636, 10830683589052435, 56355274817548, 21746300289148,
  21230501560412, 10848000830083083, 21205270724612, 1081346]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_13 : checkCert 20 2 [(13, 0), (6, 19), (0, 2), (19, 17)] [1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18] [1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18] c2_13 = true := rfl

private def c2_14 : Cert :=
  decode [20130054602824, 21753552240704, 17838018593080, 29152216182950383, 17838018593080, 21728854081780, 21737444016360, 21746027659428, 29152903377725503, 21029578474184,
  21081118081668, 21720264147256, 21728854081780, 21737444016360, 21746033950884, 29152216182960187, 15705433440968, 15707660419564, 26056675546892483, 28755223128313911,
  21737389555932, 8042252408457851, 15707660419564, 26056675546892483, 28756914271686707, 50805785035304, 28869476774578223, 50917131223532, 56414198563148, 26069869686427843,
  28869476774578219, 15656175272328, 21762926510872, 29157092044572867, 28869476774580263, 17838014398776, 28869476774578211, 15570137842456, 29161629677520927, 21771935875864,
  21771933778552, 11147161374822595, 28869476774578203, 56956307963924, 17838018593080, 21771390615796, 29161629677522963, 56415009964044, 21205270724612, 1081345]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_14 : checkCert 20 2 [(14, 0), (5, 19), (0, 2), (19, 17)] [1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18] [1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18] c2_14 = true := rfl

private def c2_15 : Cert :=
  decode [20053148043336, 54138887077956, 16772866703424, 56414682874028, 21703065403532, 8570115633188923, 21702818005216, 21753222987908, 29126241328040159, 56414682874028,
  26632792829859895, 21703077986444, 29126485067434203, 56955848753332, 56955368440108, 26619698581866623, 21771935875184, 26566822165749811, 56354568864008, 28861089810745543,
  21703080083592, 16824398250100, 26464626677911739, 21703084277900, 21703080083640, 8604131874834571, 16686829273192, 21771935875168, 26595080940826671, 56919631069392,
  56955848753340, 20128941211776, 21771935875180, 26549230046814251, 56955311882504, 10784582852937939, 56955848753340, 21067396481152, 21771931680984, 11147202177009775,
  21202662785128, 26465195828193319, 21753820676160, 21703084277820, 21084339372228, 8605207864805435, 21080983928884, 20128435798212, 8605207864805427, 56955368440268,
  29161562031786031, 16807046610984, 21187692855480, 10795290206406695, 21771935875104, 21771935875100, 21582825390276, 8612513604175899, 21771935875092, 21771935875088,
  21230637875212, 1077281, 56955848753344, 56955848753332, 21703025557640, 21771610816708, 8605200382167171, 21761735327848, 21771935875172, 26465192674078751, 21702818005216,
  21771745034372, 29126241328040159, 56414817091760, 56414682874028, 21753820676240, 21230637875292, 28827486758383643, 56920820154576, 56955848753340, 16803200630912,
  21771935875180, 26500852776706071, 21702683787488, 28853900706580495, 21230501560412, 28862396118337547, 21205270724612, 1081346]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_15 : checkCert 20 2 [(15, 0), (4, 19), (0, 2), (19, 17)] [1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18] [1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18] c2_15 = true := rfl

private def c2_16 : Cert :=
  decode [20917444018248, 21720266244160, 17905263772120, 825918167364, 29135141540466751, 17906708710008, 17906679349652, 21719997874400, 21720257855812, 9167907367946463,
  29135141540470843, 17906700321560, 17906683544036, 21711135244612, 9159248713877727, 29135141540468791, 17932054889012, 21767907246312, 27195224098867587, 21719993680356,
  20152196536469727, 29135278979422259, 17932059083396, 17932082151908, 21711940550980, 9180685969394131, 11146887570659375, 17930490413688, 17838014398936, 17932046500244,
  21771203969508, 20152092383512771, 21183731863728, 28743714830559275, 17932050694628, 21771927487096, 21711802138948, 9159451651084511, 29161598539010087, 17932050694628,
  17838014398936, 21770862133652, 29161629677525027, 17929416671876, 29161629677520927, 17929953542936, 17855194268040, 56956161163588, 29161629677525019, 21201870127736,
  29161629677520919, 17923450405336, 29157131773020179, 21230637875212, 21205270724612, 1081345]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_16 : checkCert 20 2 [(16, 0), (3, 19), (0, 2), (19, 17)] [1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18] [1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18] c2_16 = true := rfl

private def c2_17 : Cert :=
  decode [19005710665800, 21736640807304, 11129572410001475, 19006203495044, 19006224466464, 20903615334664, 9730923860858943, 19006216078024, 19006203495044, 29143969845743675,
  19031570645636, 10718284731124207, 18954309599624, 9744186718818359, 19031583228616, 27743262194272831, 18937127698904, 9744186718818355, 21737710354904, 19031558062484,
  19589142430093359, 18937525961176, 19031558062484, 28869053822013483, 18937525961176, 19031558062484, 21153729216836, 27745598321989671, 19031558062484, 29161423519090723,
  19031614685748, 29161629677520927, 19029196669652, 18954705830280, 21153332855108, 29161629677525019, 21771931681480, 29161629677520919, 21200639166480, 21230765801864,
  10870086592104463, 21205270724612, 1081345]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_17 : checkCert 20 2 [(17, 0), (2, 19), (0, 2), (19, 17)] [1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18] [1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18] c2_17 = true := rfl

private def c3_3 : Cert :=
  decode [20130658582600, 20130725691460, 56912288743828, 29139572872972351, 21102189543988, 21227414684200, 28270753032964567, 21728583549160, 29139571799234619, 21228488426196,
  21227951555272, 21085009674884, 21727912460692, 28264493855279655, 29139571799236663, 21227951555272, 21230585578024, 21119369413092, 19031209935080, 21170235768996,
  29139708164450355, 21230585578024, 29139708164442159, 21230593966792, 21085009674884, 56913494606212, 11125305359993387, 21119369413092, 16806354092424, 56337688101188,
  19031209935080, 21170235768996, 29139703869489195, 17923064994424, 21102189543988, 21230581383640, 21117899309540, 10821913232279963, 21136549282196, 16780986941832,
  56337688101188, 19031209935080, 21728310919880, 10869879393487031, 21170235768996, 11125305360011303, 21729112031880, 21205218427432, 29139639444967459, 21729112031944,
  29139708164442143, 21729112031956, 29139708164442139, 56955762704404, 21170500141384, 28884278943156243, 21204335394824, 20121999441924, 1081345]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_3 : checkCert 20 3 [(3, 0), (16, 19), (0, 3), (19, 16)] [1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18] [1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18] c3_3 = true := rfl

private def c3_4 : Cert :=
  decode [54216234238180, 21153037156520, 21151984386164, 21153305591908, 28844548520157671, 56337436514480, 21153263648904, 17906723389572, 28845075656087867, 56336614424980,
  15732410876376, 28844758902245559, 55255622549644, 56337700552800, 27026623382430007, 21151975997924, 21149158277352, 56414198431920, 21186878767268, 20131249979860,
  10828231632488603, 20122674724948, 28844630053236999, 21153718665780, 21152789692516, 28844623613923579, 21771264786536, 28844623610775799, 21151990677992, 21151990677992,
  10828369037887787, 54185522301064, 19030941499496, 27758242704662763, 18971738898892, 9713535684708667, 21152783407348, 21736770830608, 11138497352042639, 27758242704660711,
  56337436514616, 21169694703860, 28884069597057203, 21153041351060, 20130455158936, 56939258118284, 21230637875296, 20122267877460, 28862694687778987, 56371250856100,
  21148837478708, 55306103226668, 20088566644964, 20130455158952, 10138116187758747, 21186878767268, 10306794115041431, 21204587053220, 10857092168550491, 20122674724948,
  28845102499657731]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_4 : checkCert 20 3 [(4, 0), (15, 19), (0, 3), (19, 16)] [1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18] [1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18] c3_4 = true := rfl

private def c3_5 : Cert :=
  decode [20130801189080, 10306626611316811, 21135277228360, 19006190911624, 19031558062188, 21136079650916, 27589712887685191, 56320242024676, 21186618921128, 20071401455764,
  21694760681596, 21205251850328, 27195125281073219, 16583486210156, 21771784880228, 26463812982935615, 21230625292384, 10821298011769163, 21136096428148, 21694626463852,
  28834517859964983, 21230625292384, 10821298011769163, 17930494607668, 21230637875296, 27690829300631771, 21694760681596, 21694626463852, 28834639159240755, 21134804582512,
  10820998471354859, 53115537785140, 21135616049400, 19031881023600, 28834729113422055, 21188086726824, 21133462405268, 21737446113508, 11137887466686607, 21134804582888,
  10821685867448435, 21771784880228, 21136104816736, 21205251850328, 10820335972669487, 21133722452108, 21136109011056, 28834850446250255, 21133730840724, 21737446113508,
  11137887466686607, 21133730840708, 21771803754620, 21136109011056, 21694626463852, 21770862133352, 21136109011040, 21205251850328, 28834861183684651, 21230625292384,
  10821298011769163, 56319143379432, 21770862133352, 28835003991331023, 21133999276160, 21136113205356, 28835607573700647, 21135332999428, 28835678267640139, 21694490149052,
  11107582177446023, 21694626463852, 28835610761369635, 21230625292384, 10821298011769163, 56319956812032, 21134536147092, 21134536147080, 21694760681596, 21694626463852,
  21771784880228, 21205251850328, 28836300070076447, 21135320416584, 21205251850328, 28835410973034691, 21134804582516, 21694626463852, 28835476476534811, 56896178421868,
  28836304296871955, 21693955375212, 10838742058141711, 54206319104008, 20121462571012, 1081346]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_5 : checkCert 20 3 [(5, 0), (14, 19), (0, 3), (19, 16)] [1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18] [1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18] c3_5 = true := rfl

private def c3_6 : Cert :=
  decode [19896113891400, 21114788053252, 19031562256512, 21114806927480, 27757939909466183, 21153710342472, 27171997217720539, 20071401455764, 56299378180236, 17906549325960,
  56299447386240, 56299447386232, 56303278882924, 21771780685924, 21230637875296, 21205270724696, 9175178747596867, 51974230245596, 16807171981448, 16832539132020, 16830660083812,
  8449554026341063, 21703348584668, 16772409589896, 56956299575416, 8587611148917047, 56861420290264, 21771380129896, 28825444806562043, 56861420290264, 20130323038356,
  52016911221004, 8603432734689399, 21771663245480, 10812881017768039, 21205270724696, 26463972936925247, 17837347504344, 17837861306560, 28715750234526007, 21728833110152,
  10812608289442043, 20130054602900, 15704067997888, 8040494627031159, 21771793268992, 19030543040740, 11146543973273711, 21205270724696, 25901002583453755, 21677578780892,
  52987888337072, 21677572423800, 9115376830912823, 21230214316208, 10838608843901179, 19999058888852, 56955771093248, 11098921375893631, 56414873714864, 6914582975088759,
  21205270724696, 28826668774731827, 56955903279292, 26556270706166023, 26631724389632391, 21770585374908, 21753415925896, 21771782783076, 27119220659591479, 21230214316208,
  10838608843901179, 21118167810376, 27682170613008603, 19981879019668, 21117899440536, 21118698850496, 10811536859730055, 21117893149080, 56386560327872, 10812889774428279,
  21205270724696, 28825982620155951, 21185270513852, 10221925963925575, 21753418022972, 21754892321416, 21770593763532, 10811674131959867, 21676775506228, 56938593321216,
  11098785010683959, 21118167810376, 10811674265126963, 21770864230808, 10811674131957807, 21118167810376, 56369648894140, 10812891888357419, 21118167810376, 21187648684220,
  10812891888357415, 21118161518920, 21204560117948, 10812891888357411, 21771130569032, 11147231168038943, 21118929209368, 21771663245480, 10812891755186199, 21230637875216,
  21205270724616, 1077289, 19947519281220, 21753418022972, 21746027659432, 10213129871951931, 21727644025080, 10811811670526007, 21118167810376, 10213129870903347, 20119271637640,
  11147163522304047, 21727648219384, 56413665755320, 10811811670528043, 21727635636472, 56369917329592, 10812894002286631, 21117893149080, 21170487492864, 11098852656418851,
  21771130569032, 11147231168038943, 21118933403672, 21771663245480, 10812893902669847, 21230637875216, 21205270724616, 1077285, 21677578780892, 28826316715329847, 56353506918648,
  19896516544660, 21118167810376, 21084338782396, 10187016469745799, 21118167810376, 21771797528764, 10187016469745783, 21205270724696, 28831006557483043, 21677578780892,
  10812055644801335, 21169139024120, 20131390488764, 10186879030790295, 56302776811776, 11098921375893631, 56302776811776, 28818501686790263, 21205270724696, 25783162439217183,
  21169147543800, 21117874274496, 21745088135336, 10812361292122231, 21746285609128, 10812361292122223, 28835479697760279, 21151975997708, 10829806341982327, 56955490074892,
  10829806341982311, 28844204922769427, 21771780685924, 28853007353382927, 56370713985032, 20122674724868, 1081346]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_6 : checkCert 20 3 [(6, 0), (13, 19), (0, 3), (19, 16)] [1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18] [1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18] c3_6 = true := rfl

private def c3_7 : Cert :=
  decode [19913562130504, 21099639669460, 20130323038600, 56104099905836, 20130994127012, 10197283556565063, 20016507128360, 56937790112228, 21753552241112, 56104672428436,
  56282267517240, 21753820676488, 21737446113512, 28725299151638791, 21168895754484, 21737446113512, 21746036048036, 29152011098277951, 56285890805964, 56285890808000,
  28817276581974807, 21098565927464, 21100444975588, 21746027659432, 8040632300866011, 21737418850536, 56285890805964, 28818485614219735, 21134536278420, 21168872685812,
  19006199300328, 21186073460900, 29152010024536123, 21100411355620, 28817414019877595, 21099102798536, 21099908104836, 21101732626904, 21134536278420, 21100444910052,
  26619698481203591, 21169407590804, 29138814811244795, 56956169617892, 28818376092551359, 29152903377731639, 19031566450756, 17903355363392, 21728843596024, 26520305694410815,
  21101732626488, 21101736820788, 21099102797868, 21099371233320, 21099639668772, 21099908104224, 21100444975128, 21745092329640, 10820882507237399, 21151715950608, 21168895754252,
  21186073460744, 1077298, 21099639669460, 21100444910052, 19030538846436, 10804087339616731, 21134536278420, 16803843801480, 17932054888760, 56337027498308, 10803840144115975,
  21168895754484, 21737444016360, 56285867737316, 21746033950884, 29104387427162159, 19031566450756, 17903355363392, 56954691059984, 21771535319268, 8603568026161215, 21101732626488,
  18919897563356, 7477668186425399, 21101745209388, 21729097351416, 21101518717116, 10804095795335211, 21099639668772, 21099908104224, 21100444909592, 21134536278036, 21151716147216,
  21168895754252, 21186073460744, 1077290, 21101720043588, 17932077957184, 21727367201016, 21101518717116, 26619598891651135, 21101732626488, 21101736820788, 21101745209388,
  21101749403688, 21101518717112, 21746296094888, 10804097909264423, 21099908104224, 21100444909592, 21134536278036, 21151715950608, 21168872685580, 21186073460744, 1077286,
  21101753598676, 21746302386344, 26522873813272971, 21710464156132, 28845096057178443, 56896178422084, 21101720043752, 29161629677529123, 21101732626904, 21134536278420,
  21170885951736, 19028659798248, 29161629677527071, 21134536278420, 21187663102120, 29161629677522971, 21771778589064, 21771778588996, 21771266883828, 29161629677525015,
  56415009964048, 56389642813448, 20122674724868, 1081345]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_7 : checkCert 20 3 [(7, 0), (12, 19), (0, 3), (19, 16)] [1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18] [1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18] c3_7 = true := rfl

private def c3_8 : Cert :=
  decode [56268444666120, 20130813771980, 10305747216765003, 21771797529300, 10307271930153155, 28321650038540359, 56939249729888, 21753820676488, 29152899082750243,
  29152880829141055, 19006203494468, 17906691932224, 16807226442036, 21728854081784, 26619674858885183, 21084598960408, 21771797528780, 21746027659432, 10257368839362619,
  21081386123316, 21081654558768, 21082191429672, 21082459865124, 21082996736028, 21083237920792, 21134267908116, 21151447777296, 21168633610252, 21188086726664, 1077306,
  21081654559352, 21082996736564, 20018385715668, 17906738069812, 11137474076086827, 21117088039396, 21084552823256, 55221414068416, 28273271661136343, 21693821157704,
  11137474076084631, 21151447515460, 17906691932472, 21168627319028, 19006203494632, 21188086726820, 11137474076106807, 19031570645060, 17906691932224, 16806509281484,
  10795305238792255, 21084552822840, 21084557017140, 21230606483636, 21230367408304, 6914869799424051, 21082191429672, 21082459865124, 21082996736028, 21117087907864, 21134267908116,
  21151447515152, 21168627318796, 21188086726664, 1077298, 21084561212024, 21082996736564, 56303714435248, 28809030278318571, 56415005835448, 8040769504938459, 17932342198580,
  29161562031794223, 19031570645060, 17932059082816, 21770048438580, 21729093157112, 26619674858885183, 21084552822840, 14605116375224, 14605116375220, 7391233212158007,
  21084561211440, 21084338913464, 21185807515828, 4594075631095851, 21082459865124, 21082996736028, 21117087907864, 21134267908116, 21151447515152, 21168633610252, 21188086726664,
  1077290, 21084540239940, 21084544434240, 21084338913464, 10795288898832447, 21084552822840, 21084557017140, 21084338913464, 10795295341283379, 21084569600040, 21084338913464,
  10795301816240167, 21082996736028, 21117087907864, 21134267908116, 21151447515152, 21168627318796, 21188086726664, 1077286, 21084552823256, 21727098765560, 18954710024420,
  11147231168041355, 21151447515460, 21170881757432, 21084540240104, 21745763418276, 29161629677531171, 21084561212024, 21084557017640, 21117088039396, 21084552823256,
  21134267908500, 21230633746608, 10795288898832779, 56955502657860, 17929416671544, 21117079519716, 56956035334320, 28809713178120459, 21168633610484, 19028900970728,
  21187658907816, 21746300289188, 11146269095389215, 56955504755012, 29161629677520923, 21771663245480, 10855899477313931, 56955502657860, 21771663245476, 29161629677525015,
  56415009964048, 56389642813448, 20122674724868, 1081345]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_8 : checkCert 20 3 [(8, 0), (11, 19), (0, 3), (19, 16)] [1, 2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 16, 17, 18] [1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18] c3_8 = true := rfl

private def c3_9 : Cert :=
  decode [20919243375160, 10305894319393039, 20128704037064, 10305882508234827, 21099639800372, 10306100477823251, 20128706134660, 28725022126246091, 20034215018968,
  28800783974664379, 28725039306119239, 19006207688772, 56247907778624, 56248176148540, 21746015076520, 10257522385487931, 20052479050116, 10248726324971575, 21067112972476,
  10239930366167091, 21067117166780, 10231134273144879, 21065544302780, 10213404648146979, 21099635605692, 10213267209193503, 21116819472408, 21746017173672, 10820607629330455,
  21151179079696, 21168358883340, 21188086726664, 1077310, 19006207688772, 17906696126528, 56938180182296, 16804399546572, 8603838609100863, 21746027659432, 8040907111663675,
  21064206319668, 21064474755120, 21064743190572, 21065548496928, 21099639799836, 21116819669016, 21753669681540, 21133967818956, 10820607764598807, 21151179407376, 21170875465740,
  21188086726664, 1077306, 19006207688772, 17906696126528, 21067159109820, 29152895861524543, 21067373019192, 20017043604024, 20017007952060, 11138504868237367, 21064474755120,
  21064743190572, 21065548496928, 21099639799836, 21116819472408, 21133999538196, 21151179079696, 21168358883340, 21746036047880, 1077302, 19031574839364, 17906696126528,
  16804408328252, 21067373019192, 21067377213492, 21230367408304, 6915007204821043, 21064743190572, 21065548496928, 21099639799836, 21116819472408, 21133999538196, 21151179407376,
  21168358883340, 21188086726664, 1077298, 21067381408376, 21099639800372, 21067377213992, 21746300289188, 28835006273030555, 21769788391736, 56152877564116, 56955364245688,
  28800905507772807, 29161562031794223, 21067360436292, 21067364630592, 21771803820220, 8525929177417791, 21067373019192, 14453414691004, 7400029270575159, 21067381407792,
  21067385602092, 21065548496928, 21099639799836, 21116819472408, 21133999538196, 21151179079696, 21168358883340, 21746296094728, 1077290, 19029196668996, 17929685106752,
  21230501626032, 8525910722480191, 21067373019192, 21067377213492, 21067159109820, 6837079317153843, 21067385602092, 21065548496928, 21099639799836, 21116819472408, 21133999538196,
  21151179079696, 21168358883340, 21746296094728, 1077286, 21099639800372, 21067377213992, 21763207528676, 21746300289192, 11147231168041355, 19029165211880, 21187654713512,
  21745765515428, 29161629677531171, 21771770200536, 21136113467796, 16652205425032, 29161629677525023, 21170512658676, 19029196669160, 29161629677522971, 21771663245480,
  10855762071914891, 56955502657860, 29161629677522967, 56415009964048, 56389642813448, 20122674724868, 1081345]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_9 : checkCert 20 3 [(9, 0), (10, 19), (0, 3), (19, 16)] [1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17, 18] [1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18] c3_9 = true := rfl

private def c3_10 : Cert :=
  decode [55313342464272, 10306017799702719, 10223643817674827, 19966041066184, 19964967324212, 55313344561352, 20128836157624, 28320416309186863, 20130956378276, 10777708590014535,
  19006211883076, 56230727909440, 56230996279356, 20034492106808, 20017312237620, 21049933168828, 10240067771566131, 19966041065516, 19965235759136, 21099371233308, 21116547104956,
  10223684618815515, 21746017173672, 10820470190376983, 21150910644240, 21168090447884, 21188086726664, 1077310, 19006211883076, 17906700320832, 21746019270824, 8603994470484031,
  21746027659432, 8041044517062715, 21047026516020, 21047294951472, 21047563386924, 21082191560736, 21099371429916, 21116551299096, 21133731168276, 21150916936388, 56896021135928,
  29130775706210323, 21170871271436, 21188086726664, 1077306, 21737446113348, 17906700320832, 16804676372668, 29152895861524543, 21230367408304, 8041044382844987, 20017312039540,
  20017312039100, 11138504868237367, 21047294951472, 21047563386924, 21082191560736, 21099371429916, 21116551036952, 21133731168276, 21150911037456, 21168090447884, 21188086726664,
  1077302, 19031579033668, 17906700320832, 16804676698172, 21230598095028, 8041044382844987, 14605653442612, 16804676567428, 21049710870800, 21230598160644, 19004198944988,
  11147144194957363, 19966041063468, 19965235757088, 19964967321628, 21116551036952, 21133731168276, 21150910644240, 21170871271436, 21188086726664, 1077298, 21050201604728,
  21099371430452, 21116551037412, 50889497051324, 25986173792946647, 21746300289188, 28843664961702219, 29161562031794223, 19029465104452, 17929953542208, 21771803820220,
  8534725236885567, 21185270775992, 7971775284512827, 14470361776316, 7408825330042935, 21050201604144, 21050205798444, 21082191560736, 21099371429916, 21116551036952,
  21133731168276, 21150910644240, 21168090447884, 21746296094728, 1077290, 18868408483908, 17929953542208, 21049979306172, 8534725236885567, 19030505292004, 21050243547328,
  7971775150297147, 21050197409844, 21049979306172, 6845875376621619, 21050205798444, 21082191560736, 21099371429916, 21116551299096, 21133731168276, 21150911037456, 21170871271436,
  21746296094728, 1077286, 21202404508280, 21118929207780, 21153288814916, 21763176071400, 56386818539748, 21745765515428, 29161629677531171, 21202446450880, 21746296094888,
  7971754748154331, 21136109339028, 56955504755012, 29161629677525023, 21202387730744, 21746296094884, 29161629677522971, 21771793269008, 56956167454976, 28870024248693131,
  56955502657860, 29161629677522967, 56415009964048, 56389642813448, 20122674724868, 1081345]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_10 : checkCert 20 3 [(10, 0), (9, 19), (0, 3), (19, 16)] [1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17, 18] [1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18] c3_10 = true := rfl

private def c3_11 : Cert :=
  decode [20129243005112, 10232439877142603, 19980402690452, 56103179256020, 28246890999976007, 21753418023396, 29152354695645575, 19982952434456, 21099102798388, 56937790112228,
  56939256021264, 21754888127252, 21754888127192, 29152895861526715, 28154532258130263, 21753954894152, 29152887271594047, 19006216077380, 17904458465344, 21746019270824,
  8604131875883071, 21746027659432, 8041181922461755, 21746027659432, 10249001271035959, 21030115147824, 21030652018728, 21030920454180, 21099103059996, 21116282929176,
  21133462798356, 21150602829840, 21170867077132, 21188086726664, 1077306, 19006216077380, 17904458465344, 56886382625236, 28750255059109951, 21746033950896, 8041181821798459,
  20017580474704, 21720264147252, 28724553974812727, 21030115147824, 21030652018728, 21064743190564, 21099103059996, 21116282601496, 21133462798356, 21150642208784, 21170867077132,
  21188086726664, 1077302, 20935894696004, 21033005023296, 21230501626032, 8543521297401919, 21033013411896, 21033017606196, 21230367408304, 6300517576738867, 21030652018728,
  21030920454180, 21099103059996, 21116282601496, 21133462798356, 21150642208784, 21167822012428, 21188086726664, 1077298, 21033021801080, 21099103060532, 15585706836440,
  55204102144212, 21746300289188, 28869895500339751, 21133462798740, 56355239166200, 29161562031794223, 19029693694020, 17786474790976, 56414739497144, 8543521297401919,
  21033013411896, 14487541645496, 7417621390559287, 21033021800496, 21185002406072, 6282925390694443, 21030920454180, 21099103059996, 21116282929176, 21133462798356, 21745364959400,
  10829129045772307, 21170867077132, 21188086726664, 1077290, 19029733539908, 21033005023296, 16770580873524, 21170909020408, 26558123682566207, 21033013411896, 21033017606196,
  21185002406072, 21185002406068, 10768907162882099, 21033030189096, 21187644686520, 10855770660800551, 21099103059996, 21118925013016, 21133462798356, 21153284620304,
  21170464423948, 21188086726664, 1077286, 21136105210260, 16832857833780, 8543521297402251, 21771130569012, 29130843351943495, 53116743647540, 19029733540072, 21745763418276,
  29161629677531171, 19029733539908, 17786474790976, 51870928470208, 8543498613557311, 21202127749176, 21202131943476, 21202136137776, 21771667439796, 21771667439792,
  10855497998536747, 21202148720676, 21771667439792, 10856045471598623, 21118925013016, 21136105209876, 56955502657552, 21170464423948, 21746300289032, 1077278, 16770580873524,
  21771401101560, 26558123682566539, 29161629677520923, 21703220658396, 21771797463216, 28869886977511819, 56955502657860, 21200664330472, 29161629677525015, 56415009964048,
  56389642813448, 20122674724868, 1081345]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_11 : checkCert 20 3 [(11, 0), (8, 19), (0, 3), (19, 16)] [1, 2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 16, 17, 18] [1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18] c3_11 = true := rfl

private def c3_12 : Cert :=
  decode [20000803326024, 55315760480432, 28320711588186183, 56937387458620, 19004238463044, 17904726900800, 21746019270824, 8604269281282111, 21746027659432, 8041319327860795,
  21746027659432, 10240480022366263, 21013203779628, 21013472215080, 21064474951716, 21081654820896, 21116014559256, 21133194428436, 21153683079896, 21152259113368,
  29130775706210323, 21170862882828, 21188086726664, 1077306, 15604597981656, 21133193970068, 55186911985852, 24929543051549463, 13506401730740, 10758760335149771, 13505596424372,
  10793807134067335, 15604224819380, 10760106807396827, 21745092329640, 10820195312470423, 21150374363688, 21737446113512, 56102948569268, 21746027659428, 28843390149861707,
  17906738069812, 56956169617960, 16703744641416, 21150373773636, 28860982335903935, 29152903377731639, 18903166222404, 17803258298432, 21720236884276, 8552317355821119,
  21230589706420, 7989367336339515, 17932105220404, 6872263588579383, 21771264786740, 6915281981016111, 21771264786740, 6915144542062635, 21771264786740, 6915007103109159,
  21771264786740, 6914869664155683, 21116014166040, 21745067163816, 10820195312470039, 21150373773328, 21167553576972, 21188086726664, 1077298, 21737444016196, 17803654660160,
  21015829415996, 15604224819380, 7989367403448379, 21746033950900, 6872263589627959, 21746033950900, 6854671403583535, 13506133295284, 10758897774102571, 21746033950900,
  10785011175262247, 21746033950900, 10793807268284451, 21746033950900, 10811399454328859, 21135832187060, 10820195547351063, 21150374299664, 21170862882828, 21746033950728, 1077294,
  18903166222404, 21201870127168, 16770849308980, 21170909020408, 26566716838383679, 15604224819380, 10760106807396411, 56920207655132, 10855357404416055, 13388021694644,
  10760113249847343, 17906566103348, 21771797528764, 10855360524980267, 13505864859828, 10785011175262247, 13505596424372, 10795295340234787, 21118920818712, 21746285609128,
  10821683518638103, 21153280426000, 21170460229644, 21188086726664, 1077290, 18903166222404, 17803654660160, 16770849505588, 21771797528764, 8552317355823167, 15604224819380,
  10855352002152507, 17801910026548, 21771797528764, 6872263588581431, 13388021694644, 10855358444603439, 13370841825460, 10855360592087083, 17932331712820, 21771797528764,
  6837079217541159, 13505596424372, 10795295474452515, 21118430085376, 24928981484570651, 21135878324404, 10821683753519127, 21651811074268, 21229828440240, 28844896341200915,
  21170909020172, 21188086726664, 1077286, 21230637940916, 10855360592087835, 21201870061960, 16721327161896, 21770593698276, 26632821753778567, 21153280426308, 21745763418276,
  29161629677529123, 56956169552052, 10855352002152923, 21746285609128, 10821683518638487, 17803520442560, 9181350615583031, 21746296094884, 29161629677527071, 15604224819380,
  10855352002152923, 54087406190820, 29161629677522971, 21771663245480, 10855349855717771, 56955502657860, 21201850990904, 29161629677525015, 56415009964048, 56389642813448,
  20122674724868, 1081345]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_12 : checkCert 20 3 [(12, 0), (7, 19), (0, 3), (19, 16)] [1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18] [1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18] c3_12 = true := rfl

private def c3_13 : Cert :=
  decode [20018251565128, 54104709792032, 18920348188772, 27701591012282439, 17820800975636, 28763650894334139, 17820834529396, 27138243911749699, 51905531740868, 51905557103240,
  21771667439728, 21205270724696, 29161398856589503, 21745222353064, 8561113416337547, 16720924508348, 8561113416337527, 21204279689484, 10855217885087847, 26574885937487935,
  17819362328884, 14539083284600, 28860820267995331, 20129765195924, 21753552240780, 21201591009396, 21201591009388, 21230637875296, 21205270724696, 25457779977238587,
  20129786167364, 20017848911932, 20995755540536, 21754865189164, 14606190182600, 25730316087857207, 56414873714864, 7426417416472627, 20998662193196, 21201599397928, 21170460819712,
  28869618474944551, 21201599397920, 21201599397916, 21201599397912, 21201599397908, 21230637875216, 21205270724616, 1077297, 14539483840980, 28764360637679823, 20996023976068,
  20996023976064, 21201603592308, 21201603592300, 21205270724696, 25730176534982703, 20129786167364, 20017312041020, 21047026712632, 21047026712628, 21047026712624, 21047026712620,
  17820436070708, 56414739497144, 7408825230430251, 21202400509988, 21202400509984, 14556663644548, 11147231168038943, 21202400509976, 21202400509972, 21230637875216, 21205270724616,
  1077289, 20129786167364, 21754089111860, 21754223329528, 29152079817740351, 21064206581816, 21064206581812, 21064206581808, 21064206581804, 21067377475624, 17820662563124,
  21187636297912, 10855766365835303, 21202668945440, 21202668945436, 21202668947480, 21202668945428, 21230637875216, 21205270724616, 1077285, 17820838723892, 21168577642756,
  56355251749112, 19031079911724, 27701525816019175, 21188086726824, 20129786167444, 20016775170188, 21081386451076, 21084557344884, 21230637875296, 21205270724696, 397698240895011,
  56353218167040, 20129786167444, 21098566320264, 21098566320252, 21101737214068, 21203205816420, 21205270724696, 397696126957599, 21169382949112, 21136096952436, 21136096952428,
  10820101096871959, 17820838723892, 21152739950840, 20129771487380, 21153276821624, 21205270724696, 28845082098542611, 21170909020280, 21771264786532, 28853465841143823,
  56372458815496, 20122674724868, 1081346]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_13 : checkCert 20 3 [(13, 0), (6, 19), (0, 3), (19, 16)] [1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18] [1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18] c3_13 = true := rfl

private def c3_14 : Cert :=
  decode [20113009215560, 55314426691652, 21719595155768, 11138024905640267, 20986628931896, 29152217256693823, 56937897067288, 15488135528624, 28816727059993147, 17837618037048,
  56913207296248, 21170854494452, 18937129599208, 21188086726820, 29152216182960187, 21184948076732, 8041181820750539, 56955095810240, 50892040896700, 26056656219542155,
  21081118081668, 21184197296316, 8041319259703931, 21184948077256, 28860707525101759, 50891944427688, 29152903377727543, 21118912823928, 21153729216836, 10742515762205163,
  17837616070968, 21170451841268, 18937525960936, 54121499787492, 50874504511708, 56414873715320, 10846309015619763, 50891944427688, 21188086726820, 26056680915617843,
  56351351767308, 56368516956348, 28755677321106199, 21084553216644, 50788596777148, 7989367335291515, 21101733085748, 21188086726820, 29161562031794223, 56303285043472,
  21746296094884, 26056651119268331, 15655774716612, 28869474627094923, 17838014398776, 21170451841268, 18937525960936, 56385745060068, 15655499989384, 26047746309884127,
  56372004520124, 21187632431280, 21187632431272, 21188086726820, 26056680915621931, 21118973248120, 50857539076396, 56303345336524, 28827282747431403, 17838014398776,
  21170451841268, 18937525960936, 54121499787492, 50874504511708, 41314159821192, 28862466314209471, 21230501626248, 10848067804727475, 50891944427688, 21188086726820,
  26056680915619879, 15673216663860, 21230367408308, 10855901623751303, 15619535995592, 26012697262819879, 21771667439800, 8015267066022283, 21153272037700, 18937525960936,
  21188086726820, 29161629677531171, 15587053208264, 15535513600644, 15671341809972, 10855078265096827, 21728315113720, 10855078265096759, 15621412946472, 15707526201828,
  15655772684680, 56896178422084, 17838014398776, 21720396267764, 18937525960936, 21746166071460, 10855078265118751, 21204543865020, 7989502626761339, 15656171143652,
  26030360248715655, 29161629677522971, 56088536686984, 56955502657860, 21771663245476, 8024757798701367, 29161629677525015, 53022118052152, 18937261719780, 28884485101588499,
  56389642813448, 20122674724868, 1081345]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_14 : checkCert 20 3 [(14, 0), (5, 19), (0, 3), (19, 16)] [1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18] [1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18] c3_14 = true := rfl

private def c3_15 : Cert :=
  decode [20053148043336, 18954309599368, 10810746719963627, 54139069530408, 18954309468292, 27719210041874503, 17850904412336, 56385283752036, 26601551173783619, 56369857106648,
  16771390308660, 21187632496768, 21771667439724, 28860610888343739, 51922430329488, 21201188487440, 29161534114500719, 16771390308660, 10855008505432167, 26874087284414523,
  56938838687876, 28716989300082879, 21736638709988, 10736495325350027, 16720924639420, 8561113349228663, 16721188618468, 10855010652915815, 26596870801334327, 56303014380008,
  20131390488724, 21754489667716, 21771799560296, 21205270724696, 28746631081896131, 20918446260372, 16805213243532, 56200187021436, 21201196875876, 51888519383136, 21205270724696,
  26596663602722867, 21702818005212, 51905294499940, 8560152349250087, 16772866703668, 51757389447416, 56887190094044, 56955896987956, 21771396907128, 26558103281469703,
  21771667439728, 28861090884491455, 20918714695828, 21029444321416, 21202125914212, 21205270724696, 26558125830064175, 21702818005212, 21771935875176, 8560014910296615,
  16772866703668, 21729120419964, 28853885674195195, 56887190094044, 56955896987956, 21170200969476, 28861228323442879, 21045818884244, 21046624190600, 21771793269004,
  29161554515593323, 21202394349668, 21205270724696, 26549329737044011, 21702818005212, 16720911925512, 26575493604051055, 8559877471343143, 16772866703668, 21771401101416,
  28852569669372155, 56887190094044, 56955896987912, 21763209625700, 21205270724696, 26595075639220415, 21062998753428, 21703073792284, 26618237118580875, 51991294509316,
  10855763345934447, 21202662785124, 21205270724696, 26540533644021799, 21702818005212, 21771935875184, 8561295884292647, 16772866703668, 56355251749112, 56887190094044,
  16772866703668, 21168623911172, 21763209625700, 28809551276939455, 21080178622612, 21080983928968, 21771935875692, 29161554515593331, 16635023065368, 28869420973557863,
  21205270724696, 26631312072790051, 56956150677632, 28852843205101827, 51974372590216, 21134478086552, 51974368395540, 28848437646596311, 21097358491796, 21098163798152,
  51988215890044, 56956295381104, 21203199656036, 21205270724696, 26464092088713247, 20130859909268, 21702813810808, 26610805751419099, 56372442038440, 20053898823828,
  56937790111884, 56954965852348, 8605203334957175, 21745763418280, 10856175662794855, 21205270724696, 26463952535828507, 56355268526620, 10838746685507835, 21136139026692,
  21771264786680, 10821678485475439, 21763194946076, 21745763418280, 28870732750524519, 414206046246935, 21720396267620, 10837414175049743, 56372458815496, 20122674724868, 1081346]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_15 : checkCert 20 3 [(15, 0), (4, 19), (0, 3), (19, 16)] [1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18] [1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18] c3_15 = true := rfl

private def c3_16 : Cert :=
  decode [20917444018248, 20071401455684, 17905261677016, 29135174826461247, 17904726901368, 21720249467272, 9166051237431707, 21736905048296, 29135173752723515, 17906700321560,
  17904458465992, 17906691932804, 17837618037208, 9168148221659627, 53605428369800, 17602054134084, 17889157578984, 21188086726820, 29135173752733751, 17906691932804, 17889553940712,
  17889558135012, 21188028006568, 21188086726820, 29135310117939251, 53103949447816, 21771264787064, 21771264786996, 17906683544036, 29161562031792175, 53005206618660,
  56954957398500, 56140072157572, 21230367408760, 10846102924298427, 27182578608906979, 21200911532584, 53039170060680, 21153263649092, 17889553940712, 21188086726820,
  27195635308441643, 17932103123120, 27129869695453815, 17820834529832, 17838014398936, 17932046500244, 53039566422408, 21153263649092, 17889553940712, 21770853745044,
  20128111400061119, 21188086726820, 10729316321085479, 56956299575944, 21200928506488, 21101726925364, 21200924312104, 21118906794468, 17889553940712, 21188086726820,
  20154051962353699, 17929416671876, 17855194268040, 28869262093322871, 17838014398936, 56955234222484, 29161629677527071, 21200936895256, 17820796781268, 27138665788475943,
  29161629677522971, 17803654660728, 17834390520292, 27147464030030295, 17855198464392, 56956161163588, 29161629677527063, 21200911598040, 21230621098388, 9141790779115911,
  28884485101588499, 21205270724616, 20122674724868, 1081345]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_16 : checkCert 20 3 [(16, 0), (3, 19), (0, 3), (19, 16)] [1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18] [1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18] c3_16 = true := rfl

private def c4_4 : Cert :=
  decode [19868704246388, 20130448867536, 28321191550783563, 20071386775964, 28290947464825147, 55251670337840, 21152779141364, 20071390970160, 28321188329556183, 20097169162404,
  28321191550789703, 20131333865704, 27195768385308983, 19022217347236, 28321192624525379, 51948491776484, 21754888126688, 29130776779950395, 56337151230196, 19031616717032,
  19022223638692, 29130776779958331, 21151447777924, 16762641195492, 20131377971424, 21152238010540, 26874706833445275, 21711135245020, 29135166236526907, 21152789627124,
  21737444016616, 9731199811455211, 21185807254148, 56338090689060, 29130775706210487, 19022217347236, 29130776779964471, 19006234952168, 11129707701471303, 52858717149248,
  52005006352440, 16820843913844, 29130775706208311, 56896046301232, 56217445859372, 56234625728552, 56251805597732, 21151447777312, 56896046301212, 51948491776024, 21152252887060,
  21152789626892, 19022217347080, 1077298, 56386291761784, 21711403679972, 29130912071420459, 51948491776484, 52005006352856, 21152252887444, 56896031621692, 27182097571514683,
  21152789627124, 21737710354920, 9731199811455211, 19022217347236, 29130912071436335, 16820634264024, 56896312639892, 56896308445372, 52008065435832, 26628266942014231,
  56386291761784, 56286165336628, 17837601259988, 27182640884877627, 21152789627124, 19031602102760, 9744187792558315, 19022217347236, 29130913145174059, 19030941499880,
  9744187792558151, 53090019640028, 27182097571514435, 52005006352440, 16820732168816, 53004137070896, 26626640223146039, 56386291761200, 56386560196652, 56896300056616,
  56896300056612, 56268985466912, 56286165336092, 51948491776024, 21152252887060, 21152789626892, 19022217347080, 1077286, 56896300057208, 16823936616760, 21152789627124,
  21711940551200, 29161148641183979, 19022217347236, 29130912071428131, 56386828632856, 56338103271596, 26628273384458811, 52007824267512, 16823731097772, 29161629677527071,
  21153297465988, 21203494634116, 52008350650592, 21771663245484, 29161148641188331, 56955502658008, 56955502657940, 29161562031792155, 16823978559972, 21229964690052,
  56336620781764, 21187558178980, 28870732716972443, 28884485101588503, 19022223638692, 28870880792676367, 55238444976136, 20121731006468, 1081345]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_4 : checkCert 20 4 [(4, 0), (15, 19), (0, 4), (19, 15)] [1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18] [1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18] c4_4 = true := rfl

private def c4_5 : Cert :=
  decode [21131714232504, 10307245086607435, 56319915655416, 19031616716936, 21136079650936, 21230619000932, 27758693676228679, 21230619000932, 28835937442072763, 55251862487188,
  20071401455760, 21720266244232, 17906545131652, 21136083845240, 21136083845224, 21230619000932, 21203729580124, 27195743756372035, 21720249467012, 16807167721592,
  26600114504077623, 21720264147048, 28835823189231867, 21203798523996, 28833673962850535, 56370982420648, 56939111317608, 8492707743803455, 55314158256196, 21132925534272,
  21132925534264, 21694494343336, 10250070649735223, 21136096428080, 21136096428076, 21136096428072, 21135878324408, 21770857939112, 7479301347741735, 21136096428064, 21136096428060,
  21136096428056, 21136096428052, 21203742162956, 20121466765320, 1077301, 37078082267204, 55313889820736, 21133193969720, 21133193969716, 21133152027332, 21694223810788,
  21135832187064, 11147163522308147, 21136100622380, 21136100622376, 21136100622372, 56955771093244, 6914457582176291, 21136100622364, 21136100622360, 21136100622356, 21203746357260,
  20121466765320, 1077297, 20130130100436, 28321672587118663, 55271611302104, 10230584651548739, 21133462405176, 21133462405172, 21133462405168, 21135609757944, 21135836381368,
  10232478530801711, 21136104816680, 21136104816676, 21136104816672, 21136125788648, 10821685867448351, 21136104816664, 21136104816660, 21203750551564, 20121466765320, 1077293,
  20130130100436, 28321672587118663, 21133730840640, 21133730840632, 21133730840628, 21133730840624, 21133730840620, 21771669536952, 10821687981377579, 21136109010980,
  21136109010976, 21136109010972, 21136109338648, 21136109010964, 21203754745868, 20121466765320, 1077289, 20130146877652, 28321672587118663, 21133999276096, 21133999538520,
  28834998622619707, 21133999276084, 21133999276080, 21133999276076, 21133999276072, 21135341388104, 21135844769972, 10821690095308839, 21136113205280, 21136113205276,
  21136113205272, 21136113207316, 21203758940172, 20121466765320, 1077285, 20130130100436, 28321672587118663, 21134267711552, 21134267711544, 21754892321016, 10820745168947255,
  21134267711536, 21134267711532, 21134267711528, 21134267711524, 56947046940920, 10821692209236003, 21136117399580, 21136117399576, 21136117399572, 21203763134476, 20121466765320,
  1077281, 56319688376652, 56319958778028, 10821419311040763, 20130841034964, 28321672587118743, 21134536147080, 21134536147064, 21136121593960, 20121466765400, 26303025279678495,
  21135588917496, 20121466765400, 28835416308189375, 21134804582512, 21745092329640, 10821696437094507, 21203771523164, 26302201686140955, 56320239730868, 56939111317608,
  26029665575505939, 21169432625256, 20121980567640, 27191022583812111, 19021940523256, 27753639573456907, 20122674724868, 1081346]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_5 : checkCert 20 4 [(5, 0), (14, 19), (0, 4), (19, 15)] [1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18] [1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18] c4_5 = true := rfl

private def c4_6 : Cert :=
  decode [55312262431052, 20130536948004, 28320889829331019, 56104376664276, 20095692767396, 28320985392353747, 20113491429688, 19801490589940, 20088579227880, 20037041717720,
  20070676627760, 20131384197372, 28297857397168343, 19818599219364, 28321672587128903, 19021680476324, 28320917746616387, 56937924329820, 21754881835300, 28271496765903323,
  21117893214612, 21754089111856, 26617844129073547, 21118132290180, 28826897274112335, 21151984517444, 21720266244408, 16772409590152, 21151990677828, 19555065856164,
  11138093625121079, 19031616717032, 19021680738468, 29152148537231419, 19002626474052, 21720264147272, 9168153254824003, 16807037763644, 21118912430136, 21116014166064,
  21116282601516, 21116551036968, 21116819472420, 21117087907872, 56930385068204, 10812086481324063, 21117893148692, 21151984386064, 21169164189708, 19021680476168, 1077302,
  21117087908484, 50888440087000, 21117893149076, 51987976814984, 56302533738828, 21118161518824, 19021667893412, 10812498764632395, 21151984386372, 21118925013696,
  28827274493036859, 21118899847400, 21118699176248, 21169159995636, 10812773642539195, 19021680476324, 29160942482774067, 21116551037720, 21118912430552, 21117893149076,
  51987976814984, 56320525074836, 28826897274112335, 21151984386372, 56303314534972, 27180791901456699, 21169164189940, 21118899847400, 21186612429204, 10847408258812079,
  19021680476324, 29160942482774063, 21118899847236, 21118933402332, 28827274493036611, 51987976814652, 50689364273800, 10812883432638523, 21118920818736, 21118925013036,
  56303309816456, 21118161649996, 29160943556497451, 21116819472420, 21117087907872, 21117356343324, 21117893214228, 21151984386064, 21169164189708, 19021680476168, 1077290,
  21118899847236, 21118698520756, 10812878870284355, 21118698520760, 26619630835468351, 21118912430136, 21118920818736, 21118925013036, 21118929207336, 21169164189944,
  21118698520756, 10812894002286631, 21117087907872, 21117356343324, 21117893148692, 56336362766352, 21169164189708, 19021680476168, 1077286, 21118929208088, 21118912430552,
  21117893149076, 21118698520760, 26626640222095755, 19021667893412, 28826897274112335, 21151984386372, 56303314534972, 28827274493036859, 56860744941972, 27076889461918003,
  19537210704036, 10812636203583743, 21118899847400, 19021680476324, 29113251165919267, 21118937596548, 19021663699108, 28826759835158939, 21118962761912, 26626640222095755,
  21151984386372, 56353536278776, 21118899847400, 19021680738468, 29161629677533215, 21118912430552, 21117893149076, 21771797463272, 19572509966500, 10812498764632395,
  19021680476324, 29161562031792155, 21151984517444, 56354857484536, 19021680738468, 28884485101590551, 56389353406476, 20121129453880, 20122003636468, 20088421941412,
  28316452054374411, 20121194135556, 1081345]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_6 : checkCert 20 4 [(6, 0), (13, 19), (0, 4), (19, 15)] [1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18] [1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18] c4_6 = true := rfl

private def c4_7 : Cert :=
  decode [55312520380664, 20128167166136, 10305625883938891, 20130992029868, 10710921043249639, 55218010851540, 28320985392351699, 20110995818808, 19801759025396, 20088579227880,
  20037033329112, 28298009834948823, 20097169162404, 28321672587130951, 20130323038596, 56104940863764, 28725730795850059, 21098565927464, 21100444975588, 19006199300328,
  20097171259556, 28321261344006443, 28321659702220867, 19031616716868, 21720266244160, 21753820676400, 29152890492815423, 20035783688580, 20033688633672, 21754089111856,
  29152890492819515, 21098565926964, 21099102797868, 21099371233320, 21099639668772, 21099908104224, 21100444975128, 21134536278036, 21151716147216, 21168896016396, 19021418332168,
  1077306, 19006199300164, 17903382626368, 56937509093672, 26617966535641151, 21101732626488, 21754892321016, 21753147490472, 10248451447066679, 21099102797868, 21099371233320,
  21099639668772, 21099908104224, 21753147490472, 10803427793700891, 21134536146964, 21151715950608, 21168895754252, 19021412040712, 1077302, 19006199300164, 21101519306936,
  9166531904669763, 51988245250108, 21101732626488, 21101736820788, 21099102797868, 21099371233320, 21099639668772, 21099908104224, 21100444975128, 21134536146964, 21151715950608,
  21168895754252, 19021412040712, 1077298, 19006199300164, 53087752618048, 51988245250108, 21101732626488, 21101736820788, 16804894736772, 21151716147528, 29160805043802159,
  21099371233320, 21099639668772, 21099908104224, 21100444975128, 21134536278036, 56954697351184, 21168895754252, 19021412040712, 1077294, 19002892091460, 21101724237888,
  51988245250108, 17837615939892, 8040632299817019, 21101736820788, 21101745209388, 21170468618488, 21101518717112, 10804095795335211, 21099639668772, 21099908104224, 21100444975128,
  21134536146964, 56336094330896, 21168895754252, 19021412040712, 1077290, 19031566450756, 21101724237888, 51988245250108, 21101732626488, 18919945535716, 7382437151639607,
  21101745209388, 21101749403688, 21771663245492, 21771510153384, 10804097909264423, 21099908104224, 21100444975128, 21134536146964, 21151715950608, 21168896016396, 19021412040712,
  1077286, 21101720043588, 21101724237888, 56389582127356, 21170512658680, 21101518717112, 26628480615585855, 21101732626488, 21101736820788, 21101745209388, 21101749403688,
  21101753597988, 21101757857824, 21100444975128, 21134536146964, 21151715950608, 21168895754252, 21771533221896, 1077282, 56947560743304, 21186880995500, 19581099901092,
  28844077076189515, 56947560743236, 21168896016632, 19028659798248, 29161629677529119, 21101732626904, 21134536278420, 21168896016632, 29161562031790107, 21170481201396,
  21187688267944, 28884485101588503, 56389642813452, 20122272071852, 28317329301440523, 20122643267588, 1081345]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_7 : checkCert 20 4 [(7, 0), (12, 19), (0, 4), (19, 15)] [1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18] [1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18] c4_7 = true := rfl

private def c4_8_1 : Cert :=
  decode [20122674724864]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_8_1 : checkCert 20 4 [(1, 1), (18, 18), (8, 0), (11, 19), (0, 4), (19, 15)] [2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 16, 17] [2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17] c4_8_1 = true := rfl

private def c4_8_2 : Cert :=
  decode [54205521985536]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_8_2 : checkCert 20 4 [(2, 1), (17, 18), (8, 0), (11, 19), (0, 4), (19, 15)] [1, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 16, 18] [2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17] c4_8_2 = true := rfl

private def c4_8_3 : Cert :=
  decode [21168627318912, 20122003636312, 27190260327780355]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_8_3 : checkCert 20 4 [(3, 1), (16, 18), (8, 0), (11, 19), (0, 4), (19, 15)] [1, 2, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 17, 18] [2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17] c4_8_3 = true := rfl

private def c4_8_6 : Cert :=
  decode [20130411118804, 10306793041299527, 20130457256000, 21753954894100, 29152895861524539, 21151447515188, 21151447515184, 21711940551224, 11147163522304047, 21151447515176,
  21151447515172, 21151447515168, 56335794438716, 28843942859507743, 21153297203224, 21230637875220, 21205258141708, 20121718423560, 1077249]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_8_6 : checkCert 20 4 [(4, 1), (15, 18), (8, 0), (11, 19), (0, 4), (19, 15)] [1, 2, 3, 5, 6, 7, 9, 10, 12, 13, 14, 16, 17, 18] [2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17] c4_8_6 = true := rfl

private def c4_8_25 : Cert :=
  decode [55113235171476, 20130188820624, 21694494343416, 10206090352396419, 21136117399656, 21205270724700, 20122674724952, 28835129725038595]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_8_25 : checkCert 20 4 [(5, 1), (14, 18), (8, 0), (11, 19), (0, 4), (19, 15)] [1, 2, 3, 4, 6, 7, 9, 10, 12, 13, 15, 16, 17, 18] [2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17] c4_8_25 = true := rfl

private def c4_8_33 : Cert :=
  decode [53073884152020, 21186315550900, 21771927486572, 28826327120353591, 56353005699320, 20122674724952, 22670156312350923, 21186341896360, 10811949008816259, 21117088041072,
  21188088823980, 10811949009864815, 24322807020136451]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_8_33 : checkCert 20 4 [(6, 1), (13, 18), (8, 0), (11, 19), (0, 4), (19, 15)] [1, 2, 3, 4, 5, 7, 9, 10, 12, 14, 15, 16, 17, 18] [2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17] c4_8_33 = true := rfl

private def c4_8_46 : Cert :=
  decode [19031870537956, 21186878767272, 28843926852997455, 20128416727252, 10206094647363735, 21082996670608, 21168895754488, 21737446113504, 10206094647365771, 21188088823980,
  10794494295279751, 21188059463852, 10794494295279747, 21187688267948, 10794494295279739, 21771663245484, 10855916622579819, 21230637875300, 21205270724700, 20122674724952,
  24375648003840003]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_8_46 : checkCert 20 4 [(7, 1), (12, 18), (8, 0), (11, 19), (0, 4), (19, 15)] [1, 2, 3, 4, 5, 6, 9, 10, 13, 14, 15, 16, 17, 18] [2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17] c4_8_46 = true := rfl

private def c4_8_67 : Cert :=
  decode [20128402047188, 10204746027632711, 20130591473960, 20130994127016, 10786486362312771, 21168358883576, 21754888126688, 10204746027634747, 21185539080372, 10794219484481591,
  21185539080372, 10794219484481587, 21771667439796, 10794219484481583, 21185539080372, 10794219484481579, 56414974378164, 10795301816240167, 21084573796384, 21170472812792,
  11147231168038943, 21771799560372, 10855912394721307, 21230637875220, 21205270724620, 20122674724872, 1077249]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_8_67 : checkCert 20 4 [(9, 1), (10, 18), (8, 0), (11, 19), (0, 4), (19, 15)] [1, 2, 3, 4, 5, 6, 7, 12, 13, 14, 15, 16, 17, 18] [2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17] c4_8_67 = true := rfl

private def c4_8_94 : Cert :=
  decode [20130813771988, 10204883466586183, 20130591473960, 20130994127016, 10777690269290563, 21168627319032, 21754888126688, 10204883466588219, 21754892321016, 19003131166948,
  10204883466588215, 21168627319032, 10204883466586163, 21168627319032, 10204883466586159, 21170468618488, 8516033606322563, 21168627319032, 22608061822667131, 21084599091472,
  28809703580506155, 21168627319032, 4594075630045223, 21084569602080, 21170477007096, 11147231168038943, 21771667439784, 10795299636250651, 21230637875220, 21205270724620,
  20122674724872, 1077249]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_8_94 : checkCert 20 4 [(10, 1), (9, 18), (8, 0), (11, 19), (0, 4), (19, 15)] [1, 2, 3, 4, 5, 6, 7, 12, 13, 14, 15, 16, 17, 18] [2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17] c4_8_94 = true := rfl

private def c4_8_126 : Cert :=
  decode [19999595366468, 55313889820736, 21754886029480, 10239792827598907, 21188088823980, 10239792827598903, 56937788015080, 21151447515464, 17906738069808, 56355253846268,
  21084339175616, 28809693983942707, 21168627319032, 6914869798373423, 21168627319032, 6828283257686059, 21168627319032, 6828283257686055, 21084561213472, 21170477007096,
  11147231168038943, 21771667439784, 10795295341283355, 21230637875220, 21205270724620, 20122674724872, 1077249]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_8_126 : checkCert 20 4 [(12, 1), (7, 18), (8, 0), (11, 19), (0, 4), (19, 15)] [1, 2, 3, 4, 5, 6, 9, 10, 13, 14, 15, 16, 17, 18] [2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17] c4_8_126 = true := rfl

private def c4_8_153 : Cert :=
  decode [20129740030164, 10306449443915847, 20016775170112, 21754491764908, 21754886029480, 10248588887068731, 51989822308740, 21083751713100, 56921807716576, 10795044252420371,
  28809703681169463, 21754747617528, 21737444016356, 7477819751796787, 21168627319032, 18919901495524, 7477819751796783, 21168627319032, 21771535319268, 7391233211109419,
  21185807843508, 10795293193799719, 21084557019168, 21170477007096, 11147231168038943, 21771667439784, 10795293193799707, 21230637875220, 21205270724620, 20122674724872, 1077249]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_8_153 : checkCert 20 4 [(13, 1), (6, 18), (8, 0), (11, 19), (0, 4), (19, 15)] [1, 2, 3, 4, 5, 7, 9, 10, 12, 14, 15, 16, 17, 18] [2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17] c4_8_153 = true := rfl

private def c4_8_184 : Cert :=
  decode [56103839858756, 20071401455924, 28320986466093123, 56937924329828, 21754881835740, 29152899082750239, 28271767348842555, 21754892321076, 21754892321016, 18937081364708,
  8040769705220151, 21720264147252, 21168627319032, 8040769705218099, 17837615939892, 21168627319032, 8040769705218095, 56955762704636, 26055151907244075, 17837615939892,
  21168627319032, 7954183164530727, 17837880181044, 21168627319032, 7954183164530723, 21170477007096, 11147231168038943, 17834927522100, 21771264786680, 21771667439784,
  7954318456002587, 21230637875220, 21205270724620, 20122674724872, 1077249]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_8_184 : checkCert 20 4 [(14, 1), (5, 18), (8, 0), (11, 19), (0, 4), (19, 15)] [1, 2, 3, 4, 6, 7, 9, 10, 12, 13, 15, 16, 17, 18] [2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17] c4_8_184 = true := rfl

private def c4_8_219 : Cert :=
  decode [20051134777412, 20051134777408, 21753820676264, 8603719424804923, 21187551953068, 8603719424804919, 21170909020408, 21737444016356, 8603719658639411, 16804139958840,
  11147163522304047, 21170909020408, 21771535319268, 8517133117952043, 21185807974580, 10795288898832423, 21084599419148, 28809703748274211, 21084548631152, 26531669906294815,
  21771667439784, 10795288898832411, 21230637875220, 21205270724620, 20122674724872, 1077249]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_8_219 : checkCert 20 4 [(15, 1), (4, 18), (8, 0), (11, 19), (0, 4), (19, 15)] [1, 2, 3, 5, 6, 7, 9, 10, 12, 13, 14, 16, 17, 18] [2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17] c4_8_219 = true := rfl

private def c4_8_245 : Cert :=
  decode [20953858900184, 28808999407192555, 53019295810004, 20122932674648, 27094344141902027, 53087991693440, 17734807259244, 20122907508824, 27093170545240067]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_8_245 : checkCert 20 4 [(16, 1), (3, 18), (8, 0), (11, 19), (0, 4), (19, 15)] [1, 2, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 17, 18] [2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17] c4_8_245 = true := rfl

private def c4_8_254 : Cert :=
  decode [54204673163528, 19031570645112, 21771935875180, 27757190437673691, 19004458664064, 27700015063370279, 54156255690860, 27727982512572723, 19006203494544, 21205270724700,
  20122674724952, 28807553110519811]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_8_254 : checkCert 20 4 [(17, 1), (2, 18), (8, 0), (11, 19), (0, 4), (19, 15)] [1, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 16, 18] [2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17] c4_8_254 = true := rfl

private def c4_8_266 : Cert :=
  decode [20036995580372, 20130813771984, 10305762249150467]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_8_266 : checkCert 20 4 [(18, 1), (1, 18), (8, 0), (11, 19), (0, 4), (19, 15)] [2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 16, 17] [2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17] c4_8_266 = true := rfl

private def c4_8 : Cert :=
  .V 1 (.cons 1 c4_8_1 (.cons 2 c4_8_2 (.cons 3 c4_8_3 (.cons 4 c4_8_6 (.cons 5 c4_8_25 (.cons 6 c4_8_33 (.cons 7 c4_8_46 (.cons 9 c4_8_67 (.cons 10 c4_8_94 (.cons 12 c4_8_126 (.cons
  13 c4_8_153 (.cons 14 c4_8_184 (.cons 15 c4_8_219 (.cons 16 c4_8_245 (.cons 17 c4_8_254 (.cons 18 c4_8_266 .nil))))))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_8 : checkCert 20 4 [(8, 0), (11, 19), (0, 4), (19, 15)] [1, 2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 16, 17, 18] [1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18] c4_8 = true := by
  apply checkedV (by rfl)
  exact (checkedVCons h4_8_1 (checkedVCons h4_8_2 (checkedVCons h4_8_3 (checkedVCons h4_8_6 (checkedVCons h4_8_25 (checkedVCons h4_8_33 (checkedVCons h4_8_46 (checkedVCons h4_8_67
  (checkedVCons h4_8_94 (checkedVCons h4_8_126 (checkedVCons h4_8_153 (checkedVCons h4_8_184 (checkedVCons h4_8_219 (checkedVCons h4_8_245 (checkedVCons h4_8_254 (checkedVCons
  h4_8_266 (by rfl)))))))))))))))))

private def c4_9 : Cert :=
  decode [20128706134200, 10305900761843787, 20034223409624, 55130415040916, 20071393067320, 20130717303028, 28725022126248151, 55315364118712, 28320298197590087, 19006207688772,
  56247370907712, 20051403212860, 21063937884216, 20088556159204, 20019149406424, 10248726459191351, 21064474755120, 21064743190572, 21065548496928, 21099639668764, 21116819669016,
  21133999276052, 21151179079696, 21168358883340, 19020875169800, 1077314, 19006207688772, 21067364630592, 51988782121244, 26618237118580799, 20035792077188, 56937888678252,
  20035792077188, 10786248025180439, 56251462320328, 28799118767824955, 21064206319668, 21064474755120, 21064743190572, 21065548496928, 21099639799836, 21116819669016,
  21134005567876, 21133995081928, 10820607764598807, 21151179407376, 21168359276556, 19020881461256, 1077306, 19006207688772, 17903919497280, 16804407935036, 21067373019192,
  21746033950888, 10248726324971575, 21064474755120, 19982683996204, 21065548431392, 21099639799836, 21116819669016, 21133999538196, 21151179079696, 21168358883340, 19020875169800,
  1077302, 21737710354500, 21067096197304, 9166806782576707, 51988782121020, 21067373019192, 21067377213492, 20017043866148, 21067159109816, 11147163522306099, 21064743190572,
  21065548431392, 21099639799836, 21116819669016, 21133999276052, 56335557459984, 21168358883340, 19020875169800, 1077298, 19006207688772, 21067364630592, 51988782121020,
  21067373019192, 21067377213492, 21067381407792, 21771667439800, 10231134206036015, 21065548431392, 21099639799836, 21116819669016, 21133999276052, 21151179079696, 21168359276556,
  19020875169800, 1077294, 19029200863300, 21067364630592, 16652205424700, 17837615939892, 7962979223996475, 21067377213492, 21067381407792, 21067385602092, 21065548431392,
  21099639799836, 21116819669016, 21133999276052, 21151179079696, 21168358883340, 19020881461256, 1077290, 19029196668996, 52936086585408, 51836579217468, 21067373019192,
  18920346091748, 7400029270575159, 21067381407792, 21067385602092, 21065548431392, 21099639799836, 21116819669016, 21133999276052, 21151179079696, 21168358883340, 19020875169800,
  1077286, 19029200863300, 21067364630592, 16652205424700, 21067373019192, 21067377213492, 13353670541360, 21067385602092, 21065548498976, 21099639799836, 21116819669016,
  21133999538196, 56335557459984, 21168359276556, 21771533221896, 1077282, 21136113205652, 51836579217800, 21170473206008, 18851226058984, 21187688267944, 21737576136868,
  29161629677531167, 21202664489432, 21136113205652, 21170472812788, 19031881023720, 29161562031792155, 56415009964052, 56389642813452, 55307304763572, 28317325006473227,
  20122674724868, 1081345]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_9 : checkCert 20 4 [(9, 0), (10, 19), (0, 4), (19, 15)] [1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17, 18] [1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18] c4_9 = true := rfl

private def c4_10 : Cert :=
  decode [20128974569656, 10306038200797259, 20130822160868, 55314388943312, 28320436710281431, 20129247199944, 28321466428688567, 28320435636539463, 19003701592132, 56230191038528,
  20051671648316, 56234607247724, 20130042020108, 28272037931782203, 21047026516020, 20000132366520, 10240067704457267, 21047563386924, 21082191429664, 21099371429916,
  20085977186520, 21186341896360, 10223684618817563, 21133730840596, 21150910644240, 21168090447884, 19020606734344, 1077314, 19003701592132, 21050184826944, 21753808093488,
  26618393884887103, 56234550886764, 21737433530592, 10223706093652247, 28272037931782203, 21047026516020, 21047294951472, 21047563386924, 21082191560736, 21099371429916,
  21116551299096, 21133731168276, 56938421354800, 28843667980552211, 21168090906636, 19023387557896, 1077306, 19003701592132, 17904187932736, 16804676370492, 21754892321076,
  18937089753316, 8041044516016187, 21746033950888, 10248863763925047, 21047294951472, 19966040997932, 21082191429664, 21099371429916, 21116551299096, 21133730840596, 21150911037456,
  21168090447884, 19020606734344, 1077302, 21737710354500, 21185271169208, 9166944221530179, 51989050556476, 17837615939892, 8041044516014139, 21050197409844, 21116551299560,
  16804676698496, 29152815330889779, 19966041063468, 21082191429664, 19968138215452, 21116551299096, 21133730840596, 21150910644240, 21168090906636, 56956138094600, 1077298,
  18868810678340, 21050184826944, 16669385228348, 17837615939892, 7971775283464251, 21050197409844, 13370850345008, 56234607247708, 21771793269040, 29161542704435247, 21082191429664,
  11309484146716, 21116551299096, 21133730840596, 21150910644240, 21168090447884, 19023387557896, 1077294, 18868806484036, 52953228705856, 51853759086652, 17837615939892,
  7971775283464251, 21050197409844, 13370850345008, 11189006958636, 21082191429664, 11309484146716, 21116551299096, 21133730840596, 21150910644240, 21168090447884, 19020606734344,
  1077290, 18868810678340, 52953228705856, 51853759086652, 17837615939892, 7971775283464251, 18917795954916, 7408825330042935, 13370850345008, 11189006958636, 11306581688352,
  11309484146716, 21116551299096, 21133731168276, 56335289024528, 56352426885132, 19023387557896, 1077286, 18868810678340, 21202387730496, 16669385228348, 17837880181044,
  7971775283464251, 21202400313396, 13370850345008, 11189006958636, 21202949636128, 21101749600284, 21118929469464, 21136109010964, 21153288814608, 21170468618252, 21771533221896,
  1077282, 17835464393012, 7971910574934491, 21153288814916, 21170469077240, 56947548160232, 18934977921496, 18868674363716, 27675022344589543, 21737576136868, 29161629677531167,
  17835470684468, 21771667439784, 7971910574936539, 21136109339028, 17769160704312, 21771535319204, 29161562031792155, 56415009964052, 56389642813452, 20120055972152, 20122003636468,
  28317207968616459, 20122674724868, 1081345]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_10 : checkCert 20 4 [(10, 0), (9, 19), (0, 4), (19, 15)] [1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17, 18] [1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18] c4_10 = true := rfl

private def c4_11_1 : Cert :=
  decode [20122674724864]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_11_1 : checkCert 20 4 [(1, 1), (18, 18), (11, 0), (8, 19), (0, 4), (19, 15)] [2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 16, 17] [2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17] c4_11_1 = true := rfl

private def c4_11_2 : Cert :=
  decode [55307304763580, 28317320711505923]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_11_2 : checkCert 20 4 [(1, 2), (18, 17), (11, 0), (8, 19), (0, 4), (19, 15)] [2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 16, 17] [1, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 18] c4_11_2 = true := rfl

private def c4_11_4 : Cert :=
  decode [56389642813440]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_11_4 : checkCert 20 4 [(1, 3), (18, 16), (11, 0), (8, 19), (0, 4), (19, 15)] [2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 16, 17] [1, 2, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18] c4_11_4 = true := rfl

private def c4_11_5 : Cert :=
  decode [18885852463732, 9669626086557931, 28884485101586435]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_11_5 : checkCert 20 4 [(1, 5), (18, 14), (11, 0), (8, 19), (0, 4), (19, 15)] [2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 16, 17] [1, 2, 3, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18] c4_11_5 = true := rfl

private def c4_11_8 : Cert :=
  decode [18885585797188, 21202119360576, 56955597029624, 26557920745359423, 21771264786680, 10855489407551547, 21771264786680, 10855491555035191, 21771264786680, 10855493702518835,
  21771667439784, 10855497998534699, 21771799560372, 10855770660800551, 21771663245484, 10856045471598623, 56386514190688, 29161540556949531, 21136104816660, 21153284620304,
  21170464423948, 21771533221896, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_11_8 : checkCert 20 4 [(1, 6), (18, 13), (11, 0), (8, 19), (0, 4), (19, 15)] [2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 16, 17] [1, 2, 3, 5, 7, 8, 9, 10, 11, 12, 14, 16, 17, 18] c4_11_8 = true := rfl

private def c4_11_31 : Cert :=
  decode [21170464424184, 10855491555035691, 51870938956168, 56337704943940, 18969603997928, 28869883622066487, 56354836513016, 21170464948468, 18885986353384, 19023028945060,
  29161629677535235]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_11_31 : checkCert 20 4 [(1, 7), (18, 12), (11, 0), (8, 19), (0, 4), (19, 15)] [2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 16, 17] [1, 2, 3, 5, 6, 8, 9, 10, 11, 13, 14, 16, 17, 18] c4_11_31 = true := rfl

private def c4_11_42 : Cert :=
  decode [18969610289456, 10854740137084999, 21202119360576, 21202174148876, 26558103281469503, 56956307964152, 10855489407551547, 21170512658680, 10855491555035191, 21202173886732,
  56955771093244, 28869895466782771, 56956307964152, 10855497997486123, 21771667439796, 10855770660800551, 21771667439788, 10804093547186207, 21745992007848, 10812889606653979,
  21136104816660, 21153284620304, 21170464423948, 21771533221896, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_11_42 : checkCert 20 4 [(1, 8), (18, 11), (11, 0), (8, 19), (0, 4), (19, 15)] [2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 16, 17] [1, 2, 3, 5, 6, 7, 9, 10, 12, 13, 14, 16, 17, 18] c4_11_42 = true := rfl

private def c4_11_67 : Cert :=
  decode [18885986353220, 21033005023296, 51870938955836, 21170512658680, 10768902866864187, 21170512658680, 6308408510646327, 21170512658680, 10768907161831475, 21170512658680,
  10768911456798763, 56414974378164, 10855770660800551, 21188088823980, 10804093547186207, 21746296094888, 10812889606653979, 21136104816660, 21153284620304, 21170464423948,
  19022980710408, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_11_67 : checkCert 20 4 [(1, 9), (18, 10), (11, 0), (8, 19), (0, 4), (19, 15)] [2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 16, 17] [1, 2, 3, 5, 6, 7, 8, 11, 12, 13, 14, 16, 17, 18] c4_11_67 = true := rfl

private def c4_11_89 : Cert :=
  decode [21771390615804, 27684003121203271, 21033005023296, 51870938955836, 15585706836516, 56955762704636, 21170909020408, 28781522286811195, 21170909020408, 10768905014347831,
  21170909020408, 10768907161831475, 47593419964800, 15706469237204, 56956175843736, 28884054631780731, 21033059549456, 21184964659380, 24366570616660011, 21170472812792,
  10767831272523815, 21168895754488, 10802740766705695, 21170909020408, 10811536859727899, 21169432625400, 10820332952750103, 56335020589072, 21167822536716, 19023383363592, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_11_89 : checkCert 20 4 [(1, 10), (18, 9), (11, 0), (8, 19), (0, 4), (19, 15)] [2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 16, 17] [1, 2, 3, 5, 6, 7, 8, 11, 12, 13, 14, 16, 17, 18] c4_11_89 = true := rfl

private def c4_11_120 : Cert :=
  decode [18885589991492, 17835732697556, 9106472155744323, 51870938955836, 56355274817784, 10768902866864187, 21170909020408, 10768905014347831, 21170909020408, 10768907161831475,
  21170909020408, 10767693833570347, 21771667439796, 10785148513552423, 21746300289196, 10802740632487967, 21745992007848, 10811536691955739, 21133462405140, 21150642208784,
  21167822012428, 19020338298888, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_11_120 : checkCert 20 4 [(1, 11), (18, 8), (11, 0), (8, 19), (0, 4), (19, 15)] [2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 16, 17] [1, 2, 3, 5, 6, 7, 9, 10, 12, 13, 14, 16, 17, 18] c4_11_120 = true := rfl

private def c4_11_143 : Cert :=
  decode [21737433530672, 10719178084321351, 17904458596820, 21033073836440, 11120775243239491, 21133462405528, 29152353621903423, 21167822012664, 10768902866864187, 21170867077368,
  10768905014347831, 56937788015080, 21030056429956, 17906738069808, 21167822536956, 21185002471616, 28783305704876083, 21167822012664, 10767693833570347, 21185002274996,
  10785148513552423, 56372435746988, 10802740632487967, 21746033950888, 10811536691955739, 21133462405140, 21150642208784, 21167822012428, 19023383363592, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_11_143 : checkCert 20 4 [(1, 12), (18, 7), (11, 0), (8, 19), (0, 4), (19, 15)] [2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 16, 17] [1, 2, 3, 5, 6, 8, 9, 10, 11, 13, 14, 16, 17, 18] c4_11_143 = true := rfl

private def c4_11_173 : Cert :=
  decode [19003970027588, 21033005023296, 21719458840884, 26618531323840575, 21746027659436, 21746033950888, 8041181821800507, 21754892321016, 21753281708420, 10232233651603659,
  6308408510648375, 21754892321016, 10767418955663411, 21754892321016, 10767693833570347, 21185002274996, 10785148513552423, 21188088823980, 10802740632487967, 21746033950888,
  10811536691955739, 21133462405140, 21150642208784, 21167822536716, 19020338298888, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_11_173 : checkCert 20 4 [(1, 13), (18, 6), (11, 0), (8, 19), (0, 4), (19, 15)] [2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 16, 17] [1, 2, 3, 5, 7, 8, 9, 10, 11, 12, 14, 16, 17, 18] c4_11_173 = true := rfl

private def c4_11_199 : Cert :=
  decode [19003970027588, 21720266244160, 51989318992148, 26618507701520447, 21754860863876, 21754860863816, 21737446113508, 21754886029480, 29152217256697915, 21754491764908,
  21754886029480, 10249001203929143, 21167554101496, 10767418955663411, 21168090972408, 10767693833570347, 21168358883576, 10767831272523815, 21168895754488, 10802740766705695,
  21169122443512, 10811536859727899, 21753686458616, 10820332952750103, 21753954894100, 29152895861524499, 17920787421196, 19023383363592, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_11_199 : checkCert 20 4 [(1, 14), (18, 5), (11, 0), (8, 19), (0, 4), (19, 15)] [2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 16, 17] [1, 2, 3, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18] c4_11_199 = true := rfl

private def c4_11_228 : Cert :=
  decode [20017580476968, 20131384197368, 10811536859728359, 20071401455924, 28320986466093531, 20130188820884, 20071401455928, 20130725691636, 19003970027752, 20054221586824,
  20130457256260, 28321398782955739, 19020338299044, 28320574149249027]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_11_228 : checkCert 20 4 [(1, 16), (18, 3), (11, 0), (8, 19), (0, 4), (19, 15)] [2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 16, 17] [1, 2, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18] c4_11_228 = true := rfl

private def c4_11_242 : Cert :=
  decode [20051940084104, 21033465938132, 10306793041299783, 20037008163288, 28246616122067159, 28320573075494915]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_11_242 : checkCert 20 4 [(1, 17), (18, 2), (11, 0), (8, 19), (0, 4), (19, 15)] [2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 16, 17] [1, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 18] c4_11_242 = true := rfl

private def c4_11_248 : Cert :=
  decode [20112203909588, 55221397029332, 55006515298716, 21133450215832, 20088579227876, 10232439877149015, 20920283562396, 28321255975291167, 20130853618072, 10518382492256455,
  20130992029864, 28724760133249027]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_11_248 : checkCert 20 4 [(1, 18), (18, 1), (11, 0), (8, 19), (0, 4), (19, 15)] [2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 16, 17] [2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17] c4_11_248 = true := rfl

private def c4_11 : Cert :=
  .C 1 (.cons 1 c4_11_1 (.cons 2 c4_11_2 (.cons 3 c4_11_4 (.cons 5 c4_11_5 (.cons 6 c4_11_8 (.cons 7 c4_11_31 (.cons 8 c4_11_42 (.cons 9 c4_11_67 (.cons 10 c4_11_89 (.cons 11
  c4_11_120 (.cons 12 c4_11_143 (.cons 13 c4_11_173 (.cons 14 c4_11_199 (.cons 16 c4_11_228 (.cons 17 c4_11_242 (.cons 18 c4_11_248 .nil))))))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_11 : checkCert 20 4 [(11, 0), (8, 19), (0, 4), (19, 15)] [1, 2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 16, 17, 18] [1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18] c4_11 = true := by
  apply checkedC (by rfl)
  exact (checkedCCons h4_11_1 (checkedCCons h4_11_2 (checkedCCons h4_11_4 (checkedCCons h4_11_5 (checkedCCons h4_11_8 (checkedCCons h4_11_31 (checkedCCons h4_11_42 (checkedCCons h4_11_67
  (checkedCCons h4_11_89 (checkedCCons h4_11_120 (checkedCCons h4_11_143 (checkedCCons h4_11_173 (checkedCCons h4_11_199 (checkedCCons h4_11_228 (checkedCCons h4_11_242 (checkedCCons
  h4_11_248 (by rfl)))))))))))))))))

private def c4_12 : Cert :=
  decode [20113116105092, 21212627732808, 20560889514340, 28255265950271779, 28724620546807883, 21116009972196, 55313868849616, 28320711588188375, 56369106127020, 28320710514446407,
  21012398473688, 20130188820884, 20052208519560, 20130457256260, 20071401455928, 20130725691636, 19004238463208, 19020069863588, 10306313078718531, 19031616716868, 21015825219648,
  21753820676400, 26618668762794047, 20035804660100, 21150374297928, 21737446113508, 21754886029480, 29152217256697915, 21737446113508, 21737446113504, 10240480021319735,
  21013203779628, 21013472215080, 21064474951716, 21081654820896, 21116014559256, 21133194428436, 21754089111856, 28843393102645267, 21167554166796, 19023379169288, 1077306,
  18902767765572, 21015825219648, 21753818579252, 26566854277335103, 21015833608248, 48605281333604, 21015879811360, 28774510719143991, 21013203779628, 21013472215080,
  21064474951716, 21081654558752, 21116014559256, 21133193969684, 21150373773328, 21167553576972, 19023379169288, 1077302, 18902769860676, 52987601295724, 27129640988444739,
  51888118825020, 17837615939892, 7989367402399803, 21771803754724, 6872263588579383, 13506410119212, 13506141683752, 13505873248292, 13505604812832, 21116014559256, 21133193969684,
  21150373773328, 21167553576972, 19020069863432, 1077298, 21015821025348, 52987580055616, 51888118825020, 21015833608248, 18901421392100, 6872263588579383, 21771264786740,
  13506401796280, 6915282014572591, 13506141683752, 13505873248292, 13505604812832, 21116014559256, 21133194428436, 56334752153616, 56351881625612, 19023379169288, 1077294,
  18902765666372, 17802178527700, 9115267309242435, 51888118825020, 17837615939892, 7989367402399803, 18902765666532, 6872263588579383, 13388030083116, 17906738069812,
  13506133426360, 10855360524980267, 13505873248292, 13505604812832, 21116014559256, 21136100622356, 21153280426000, 21170460229644, 19022976516104, 1077290, 18903166222404,
  21201850990656, 16703744835644, 21201859379256, 18902765666532, 6872263588579383, 13388030083116, 13370850213928, 18903166222564, 21771663245492, 10855768513318951, 13505604812832,
  21118921211928, 21136100622356, 21153280426000, 21170460229644, 19022976516104, 1077286, 21201846796356, 21201850990656, 16832857833780, 51888510992568, 26566854277337151,
  21201859379256, 21201863575604, 13388030083116, 13370850213928, 13353670344740, 21084561475616, 21118921211928, 21136101081108, 56337704943632, 56354834415628, 21771533221896,
  1077282, 51888118825352, 15654157877720, 18952692564200, 19581632577700, 8552452647295367, 56947571228996, 21170512658824, 56947571228996, 28853674449047803, 19022976516260,
  29161629677529119, 21201859379672, 21136100622740, 56386223081780, 29161562031790107, 21201850990904, 21230631584296, 9678352554133735, 28884485101588503, 56389642813452,
  20119519232312, 20122003636468, 28317207968616459, 20122674724868, 1081345]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_12 : checkCert 20 4 [(12, 0), (7, 19), (0, 4), (19, 15)] [1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18] [1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18] c4_12 = true := rfl

private def c4_13 : Cert :=
  decode [20019855556780, 10250020184918091, 20086834397252, 19004505063488, 18919947894840, 18919947894836, 20998641221680, 20998641221676, 18919947894824, 18919947894820,
  18919947894816, 18920212135964, 18920212135960, 18920212135956, 18920212135948, 18920212135944, 1077317, 21184465666176, 28860812718246071, 21201582620784, 20119250862168,
  27138243911751747, 16771124035892, 56355274817784, 20052478853268, 20122674724952, 28860814867833019, 18954307371232, 8561113415288971, 16720924639416, 26575650370357363,
  21201586817124, 26574885937487935, 21170456690808, 10837622410709243, 20018387550356, 49723455373432, 28860817013215423, 55204233937044, 21201591009392, 21201591009384,
  25457779977234491, 20017840521428, 10250168192469063, 55313889820736, 20995755540536, 18919918534884, 54188608454880, 7478369339838519, 15070958924164, 21184419528888,
  56930382971052, 7478369373394995, 20998662193196, 21201599397928, 21201599397924, 54087404093664, 7426417415424035, 21201599397916, 21201599397912, 21201599397908, 21205270724620,
  20122674724872, 1077297, 53116737356084, 25431882392930507, 20996023976064, 21201603592304, 18918064652512, 7417756613871727, 20122674724952, 25730176534980655, 20019153338580,
  10250168192469063, 21047026712640, 21047026712632, 21047026712628, 21047026712624, 21047026712620, 56956175843716, 21187636363448, 10855628960436267, 21202400509988,
  21202400509984, 21202400509980, 14554109444484, 11147163522304027, 21202400509972, 21205270724620, 20122674724872, 1077289, 20019149144276, 10250168192469063, 20131384197368,
  10306450517657667, 21064206581816, 21064206581812, 21064206581808, 21064206581804, 21067377475624, 17820436070708, 21185489076404, 10786497268551719, 21202668945440,
  21202668945436, 21202668945432, 21202668947476, 21205270724620, 20122674724872, 1077285, 20019144949972, 10250168192469063, 21081386451008, 21081386451000, 21081386450996,
  21081386450992, 21081386450988, 21084557344808, 21084557344804, 56947571229004, 14587936506068, 21187636232376, 28808043676309539, 21202937380892, 21202937380888, 21202937380884,
  21205270724620, 20122674724872, 1077281, 56336038297932, 20019834585300, 10250168192469143, 21098566320264, 21101737214072, 21101737214064, 21203205816420, 20122674724952,
  25339017891428383, 55204233937044, 20130188820624, 21136096428144, 21136096428136, 21205270724700, 20122674724952, 28834499606360087, 20019847168148, 20130457256080,
  21150105927816, 21150105337988, 56337704943732, 21771803754600, 21153276231780, 21205258141788, 20121718423640, 28843255663708179, 56354471542964, 28852031657609947,
  56353800651160, 21170456690804, 10839479648522451, 21170456035452, 21170456035440, 20122003636312, 27189652757686287, 19581630480500, 9739486950852863, 20019327074452,
  19019801428112, 14607997862004, 21205270724700, 27754091618773003, 20122674724868, 1081346]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_13 : checkCert 20 4 [(13, 0), (6, 19), (0, 4), (19, 15)] [1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18] [1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18] c4_13 = true := rfl

private def c4_14 : Cert :=
  decode [20921076285624, 10258965359233099, 18937391743080, 27710129510025287, 17905261543560, 17837618036856, 28860473516495035, 20036773415060, 56102281543824, 17905261543560,
  17837615939716, 17837880180840, 21201314250852, 53022118051932, 27147464028995651, 56088268251316, 15656036860008, 26029665575505983, 21170854494324, 10837487152793851,
  21187632431220, 28860681755297983, 20978307301520, 21201326833776, 21201326833768, 26302201686140983, 21151930515788, 20980939227408, 21771935875180, 28825788098810071,
  21753552240776, 28716853976111595, 15671344038112, 15672923193480, 26038125516034359, 50855713898800, 15654162071940, 21169707352392, 21230629486692, 26003874661800191,
  21230637875300, 26003078652103207, 50855713898800, 20037039620244, 21205270724700, 26003898988765379, 15672952422704, 18937129599204, 8041319259705479, 50855713898800,
  7989367335291003, 15673216663856, 21745765515432, 7989502626762859, 26302062133264435, 55221413806148, 21029578473536, 21029578473528, 21720264147252, 8041181921413175,
  21029578473520, 21771264786740, 21187632234680, 8041181921415215, 21202127945768, 21202127945764, 21202127945760, 15671069311280, 7980706533738527, 21202127945752, 21202127945748,
  21202127945740, 20122674724872, 1077293, 55221413806148, 21046758342720, 15705164810584, 28790311937378363, 21046758342708, 21046758342704, 21050193477676, 50891919459012,
  56414995480916, 29161562031788075, 21202396381220, 21202396381216, 21202396381212, 21201372971208, 7971910575982619, 21202396381204, 21202396381196, 20122674724872, 1077289,
  55221413806148, 21063938211904, 21063938211896, 21063938211892, 21063938211888, 21067373346860, 21067373346856, 56385829011844, 21187632103604, 10855764218351655, 21202664816672,
  21202664816668, 21202664816664, 15653352571268, 10870086592104471, 21202664816652, 20122674724872, 1077285, 55221413806148, 20088581325028, 10258965359233091, 21081118081080,
  21081118081076, 21081118081072, 21084553216044, 21084553216040, 21084553216036, 15673350881588, 10855901623748643, 21202933252124, 21202933252120, 21202933252116, 21202933252108,
  20122674724872, 1077281, 55221413806148, 21098297950272, 21098297950264, 21098297950260, 21098297950256, 21101733085228, 21101733085224, 21101733085220, 21101733085216,
  50828711569956, 21170512658680, 11147231168040991, 21203201687576, 21203201687572, 56389615550476, 20122674724872, 1077277, 20033533978692, 21115477819456, 21115477819448,
  21115477819444, 21115477819440, 21118912954412, 21118912954408, 21118912954404, 21118912954400, 21118912954396, 21745763418280, 10856176434546715, 21203470123028, 21203470123020,
  20122674724872, 1077273, 18936573853948, 28842744998791399, 56371250856104, 21153272037480, 28843156145444883, 21170902663340, 10838447077984827, 54121891758308, 21728835207304,
  21729120485496, 28853463693660375, 21170451841128, 20122003636312, 27189515352287247, 19581351559304, 26036921247467831, 19022968914040, 27754364349190155, 20122674724868, 1081346]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_14 : checkCert 20 4 [(14, 0), (5, 19), (0, 4), (19, 15)] [1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18] [1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18] c4_14 = true := rfl

private def c4_15 : Cert :=
  decode [20053938669640, 20053953284408, 51999102142768, 17919829285108, 20097169162404, 28282015108309063, 18954173155560, 28282159961737283, 21132926189976, 26596881538746923,
  21754888126688, 11120776316979515, 17919829285108, 19031616717032, 19581362045180, 11111980223957159, 29126378733447227, 16762641195560, 21720264147252, 21746033950892,
  26617844129075687, 21187632496820, 8859688774928859, 51687178772884, 21719456743888, 26601901210470715, 16772466148040, 16771386114520, 29135173752721719, 17919829285108,
  18954309468392, 51974009786596, 19023425306788, 26619630835486775, 16720924508728, 29126377659697707, 16807037764152, 29126377659697639, 56887445881136, 26584309024426459,
  51687178772884, 51956160928056, 17919829285108, 18954309468392, 19023425306788, 26619630835482675, 16789643854048, 26575512931404331, 21746300289196, 26617844129073639,
  16738104312112, 26584309024426459, 51687178772884, 56903828832724, 8587502667434299, 17919829285108, 18954309468392, 19023425306788, 26619630835482671, 16789643854048,
  26575512931404331, 21187551953068, 26617844129073639, 56368246493364, 8859688774928859, 51687178772884, 16771386114516, 8587502667434299, 17919829285108, 18954705830120,
  19023425306788, 26619630835482667, 51905567129784, 8582472291846699, 21187684073644, 28827280901933543, 16771390308656, 26584309024426459, 51687178772884, 51956775322332,
  26601899029432635, 17919829285108, 18954705830120, 19023425306788, 26619630835482663, 56956161163488, 26575512931404331, 21771667439788, 26617844129073639, 56956161163568,
  26584309024426459, 51687178772884, 56956117123776, 29161554515593531, 17919829285108, 18954158608616, 19023028945060, 28869337221709859, 16652469273300, 51871207391944,
  21187630403756, 19581636772004, 26566851056114295, 56351196649720, 16789901803816, 16790046507288, 26632792695640291, 29161629677527071, 21771266883832, 26557920745360075,
  16718777025304, 16772862509368, 21771264786676, 21771797463272, 8561248639656487, 16738106540736, 51922478563596, 29161554515595739, 16789585264856, 29161553441851799,
  29161562031792155, 56388650991868, 16789908095200, 26575512931406379, 51922740773588, 16771386179896, 21230365245612, 21187558178980, 8570044732678615, 28884485101588503,
  21204738048164, 28884205928712503, 18954705830120, 28871497120485391, 20118848342328, 20122003636468, 10302809459134475, 20122674724868, 1081345]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_15 : checkCert 20 4 [(15, 0), (4, 19), (0, 4), (19, 15)] [1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18] [1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18] c4_15 = true := rfl

private def c5_5_1 : Cert :=
  decode [20121462571008]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_5_1 : checkCert 20 5 [(1, 1), (18, 18), (5, 0), (14, 19), (0, 5), (19, 14)] [2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17] [2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17] c5_5_1 = true := rfl

private def c5_5_2 : Cert :=
  decode [54206327291904]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_5_2 : checkCert 20 5 [(2, 1), (17, 18), (5, 0), (14, 19), (0, 5), (19, 14)] [1, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 18] [2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17] c5_5_2 = true := rfl

private def c5_5_3 : Cert :=
  decode [18971734704296, 17922369126548, 55315097780368, 20071246266456, 9132987206606851]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_5_3 : checkCert 20 5 [(3, 1), (16, 18), (5, 0), (14, 19), (0, 5), (19, 14)] [1, 2, 4, 6, 7, 8, 9, 10, 11, 12, 13, 15, 17, 18] [2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17] c5_5_3 = true := rfl

private def c5_5_8 : Cert :=
  decode [50840404824240, 20121448087644, 26029665575505923]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_5_8 : checkCert 20 5 [(4, 1), (15, 18), (5, 0), (14, 19), (0, 5), (19, 14)] [1, 2, 3, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18] [2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17] c5_5_8 = true := rfl

private def c5_5_11 : Cert :=
  decode [20131390488720, 20121466765404, 20121462571096, 28835416341747899, 20131338059980, 10307274077636759, 21134804648076, 21134804648044, 56388170612832, 20036882597980,
  20121462571096, 26302201686145027]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_5_11 : checkCert 20 5 [(6, 1), (13, 18), (5, 0), (14, 19), (0, 5), (19, 14)] [1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 15, 16, 17, 18] [2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17] c5_5_11 = true := rfl

private def c5_5_23 : Cert :=
  decode [19887658240068, 19879068305472, 20130994127016, 10820882574346303, 19021923745960, 10820882574346295, 21746033950888, 10820882574346291, 21100444844520, 56413934190776,
  8050113206292527, 15722877356072, 21746296094888, 10820882574346279, 21746300289192, 10820882574346275, 21745763418280, 10821694323165215, 15724462802968, 56388170612752,
  20121466765560, 10302809459132431, 20121462571016, 1077249]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_5_23 : checkCert 20 5 [(7, 1), (12, 18), (5, 0), (14, 19), (0, 5), (19, 14)] [1, 2, 3, 4, 6, 8, 9, 10, 11, 13, 15, 16, 17, 18] [2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17] c5_5_23 = true := rfl

private def c5_5_47 : Cert :=
  decode [16807073415300, 16804140155004, 26024863903781255, 21135597175036, 28835678267640139, 50906976819384, 17906679349364, 27189834149794103, 56319952486648, 54215573635324,
  19031616716932, 19006190911604, 27752784103217383, 54206327292072, 19930205259924, 21135616049400, 21186612428972, 10820745168949375, 20121462571096, 26025877516077059]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_5_47 : checkCert 20 5 [(8, 1), (11, 18), (5, 0), (14, 19), (0, 5), (19, 14)] [1, 2, 3, 4, 6, 7, 9, 10, 12, 13, 15, 16, 17, 18] [2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17] c5_5_47 = true := rfl

private def c5_5_67 : Cert :=
  decode [54138906476768, 56318367432900, 21133999538316, 16804408590464, 15724454414444, 26025874328398215, 56956156969072, 26064838136432971, 53116737290452, 53108271153348,
  17906562367616, 17921095630956, 27190727234560311, 53115395113144, 28835823189231867, 19006207688832, 19030635315308, 27664509743141095, 56319709282632, 28835004125546695,
  54206327292072, 20131338059980, 10305899688102039, 21151179145544, 21136549216432, 10820607763550339, 21230497366184, 8050920660142191, 20121462571096, 26025874328410115]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_5_67 : checkCert 20 5 [(9, 1), (10, 18), (5, 0), (14, 19), (0, 5), (19, 14)] [1, 2, 3, 4, 6, 7, 8, 11, 12, 13, 15, 16, 17, 18] [2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17] c5_5_67 = true := rfl

private def c5_5_97 : Cert :=
  decode [19964564998212, 19964430780480, 21133731168316, 21133731168308, 21133731168304, 21136109338668, 21136109338664, 21136109338660, 21136109338656, 21136109338652,
  21136109338648, 56388170612752, 20121423314956, 20121462571016, 1077249]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_5_97 : checkCert 20 5 [(10, 1), (9, 18), (5, 0), (14, 19), (0, 5), (19, 14)] [1, 2, 3, 4, 6, 7, 8, 11, 12, 13, 15, 16, 17, 18] [2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17] c5_5_97 = true := rfl

private def c5_5_112 : Cert :=
  decode [19981744867396, 19981610649664, 20131363225852, 10230584652597311, 56938058547688, 10820332952750135, 21116282536424, 21185002012856, 10821685867450419, 21134804976104,
  56413934190776, 10821685867450415, 15721803614248, 56955236319720, 21187644424376, 10821685867450407, 21118924947944, 21230637940920, 10821685867450403, 21203482116584,
  56413934190776, 10821685867450399, 15724446025752, 56388170612752, 20036861626380, 20121462571016, 1077249]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_5_112 : checkCert 20 5 [(11, 1), (8, 18), (5, 0), (14, 19), (0, 5), (19, 14)] [1, 2, 3, 4, 6, 7, 9, 10, 12, 13, 15, 16, 17, 18] [2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17] c5_5_112 = true := rfl

private def c5_5_139 : Cert :=
  decode [19998924736580, 19998790518848, 21135610347772, 10239380745619519, 21753686458620, 19031616717028, 10239380745621559, 21771803754748, 21746033950888, 10241274590269491,
  21136131948796, 19021946814632, 6916351427874863, 15724441831464, 21135341388104, 21136549216432, 8050914217693223, 21771784880380, 21746300289192, 6925010081943587,
  21745763418280, 8050914217691167, 15724441831448, 56388170612752, 20036857432076, 20121462571016, 1077249]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_5_139 : checkCert 20 5 [(12, 1), (7, 18), (5, 0), (14, 19), (0, 5), (19, 14)] [1, 2, 3, 4, 6, 8, 9, 10, 11, 13, 15, 16, 17, 18] [2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17] c5_5_139 = true := rfl

private def c5_5_166 : Cert :=
  decode [16721188749420, 25953522517281159, 20129786167440, 21135341387904, 26064829546500427, 17887814090972, 17820700311660, 25955515382108471, 21135609757820, 26064829545449723,
  20088556159120, 21230619000940, 20121466765404, 26063581051099367, 54206327292072, 20016104605844, 21745763418280, 8050912070207599, 20121462571096, 25955515382122499]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_5_166 : checkCert 20 5 [(13, 1), (6, 18), (5, 0), (14, 19), (0, 5), (19, 14)] [1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 15, 16, 17, 18] [2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17] c5_5_166 = true := rfl

private def c5_5_186 : Cert :=
  decode [54139082113248, 10821425082403067, 50882352062692, 51974243222232, 16807226376320, 16832857768044, 26608909861001439, 54206327292072, 16820509868124, 26507106253285379]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_5_186 : checkCert 20 5 [(15, 1), (4, 18), (5, 0), (14, 19), (0, 5), (19, 14)] [1, 2, 3, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18] [2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17] c5_5_186 = true := rfl

private def c5_5_196 : Cert :=
  decode [20071401455684, 20071401455680, 17906545131580, 21720266244324, 9168151107340343, 17906545131568, 17906545131564, 17906545131560, 21770864231028, 9168182245853223,
  17923456565280, 17923456565276, 21230621098472, 10870086592104475, 17920021430288, 20122674724876, 20121462571016, 1077249]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_5_196 : checkCert 20 5 [(16, 1), (3, 18), (5, 0), (14, 19), (0, 5), (19, 14)] [1, 2, 4, 6, 7, 8, 9, 10, 11, 12, 13, 15, 17, 18] [2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17] c5_5_196 = true := rfl

private def c5_5_214 : Cert :=
  decode [50908692288216, 19006190911616, 19031558062188, 27633654698088451]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_5_214 : checkCert 20 5 [(17, 1), (2, 18), (5, 0), (14, 19), (0, 5), (19, 14)] [1, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 18] [2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17] c5_5_214 = true := rfl

private def c5_5_218 : Cert :=
  decode [55314502189684, 20130130100476, 55314502189264, 10307245086611459]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_5_218 : checkCert 20 5 [(18, 1), (1, 18), (5, 0), (14, 19), (0, 5), (19, 14)] [2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17] [2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17] c5_5_218 = true := rfl

private def c5_5 : Cert :=
  .V 1 (.cons 1 c5_5_1 (.cons 2 c5_5_2 (.cons 3 c5_5_3 (.cons 4 c5_5_8 (.cons 6 c5_5_11 (.cons 7 c5_5_23 (.cons 8 c5_5_47 (.cons 9 c5_5_67 (.cons 10 c5_5_97 (.cons 11 c5_5_112 (.cons
  12 c5_5_139 (.cons 13 c5_5_166 (.cons 15 c5_5_186 (.cons 16 c5_5_196 (.cons 17 c5_5_214 (.cons 18 c5_5_218 .nil))))))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_5 : checkCert 20 5 [(5, 0), (14, 19), (0, 5), (19, 14)] [1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18] [1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18] c5_5 = true := by
  apply checkedV (by rfl)
  exact (checkedVCons h5_5_1 (checkedVCons h5_5_2 (checkedVCons h5_5_3 (checkedVCons h5_5_8 (checkedVCons h5_5_11 (checkedVCons h5_5_23 (checkedVCons h5_5_47 (checkedVCons h5_5_67
  (checkedVCons h5_5_97 (checkedVCons h5_5_112 (checkedVCons h5_5_139 (checkedVCons h5_5_166 (checkedVCons h5_5_186 (checkedVCons h5_5_196 (checkedVCons h5_5_214 (checkedVCons
  h5_5_218 (by rfl)))))))))))))))))

private def c5_6 : Cert :=
  decode [19999058887284, 21118361665788, 20084958232784, 21186275836076, 10307247234097227, 56299111907656, 56302737883388, 19002626474112, 21118899847280, 27754366496677959,
  56303032860848, 27075789950290711, 21118686593200, 25501970893637963, 17885934977252, 53021665067476, 27173755671283919, 17903114846332, 17700177641584, 21745763418280,
  10812878870284399, 27079632875436099, 20054221586500, 20054033039424, 55238593675324, 16803603218484, 16803603218480, 16803603218476, 16803603218472, 16803603218468,
  16600666013728, 21745763418280, 10812881017767967, 16600930254872, 21203465406480, 16600930254860, 20121198329864, 1077309, 21115477295172, 21115477295168, 20033418625084,
  21118912430132, 21118912430128, 21118912430124, 21118912430120, 15704091590692, 21118912430112, 21118912430108, 21230637875224, 21203469598736, 20121198329868, 20121198329864,
  1077305, 20129517731908, 21116014166080, 19999058886716, 21116014166068, 21746033950888, 6914594988623923, 21118920818732, 21118920818728, 21118920818724, 21118920818720,
  21745763418280, 10812887460218911, 21118920818712, 21203477987344, 20121198329868, 20121198329864, 1077297, 19981879017540, 21116282601536, 19981879017532, 21116282601524,
  21116282601520, 21117893149080, 21118656577720, 10812889774428207, 21118925013032, 21118925013028, 21118925013024, 21118925013020, 12202883743768, 21203482181648, 20121198329868,
  20121198329864, 1077293, 21116551036996, 19964699148352, 19964699148348, 21116551036980, 21116551036976, 21116551036972, 21118161518920, 10812891888355371, 21118929207332,
  21118929207328, 21118929207324, 21118929207320, 21203486375952, 20121198329868, 20121198329864, 1077289, 21116819472452, 21116819472448, 19947519279164, 21116819472436,
  21116819472432, 21116819472428, 21116819472424, 56955773190392, 21118664966320, 10812894002286631, 21118933401632, 21118933401628, 21118933401624, 21203490572304, 20121198329868,
  20121198329864, 1077285, 56352995213560, 20121198329948, 28826345370816711, 21117087907988, 21117087907968, 21117087907964, 21118937596012, 25730176534980643, 21117356343364,
  21117356343360, 19899419000892, 19899419000884, 21117356343344, 21117356343340, 21117356343336, 21117356343332, 21117356343328, 21745763418280, 10812898230143007, 21118941790232,
  21203498958864, 20121198329868, 20121198329864, 1077277, 20121175261272, 28826757654120635, 21117893214356, 21117893148812, 21117893148780, 21203507282016, 20121198329944,
  25457779977236503, 21151984517268, 21151984517264, 21151984386156, 20121708134492, 20121707937880, 26627662495623187, 53106536808624, 17922168914028, 27138243911749647,
  54206050468168, 27753502134503435, 20122674724868, 1081346]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_6 : checkCert 20 5 [(6, 0), (13, 19), (0, 5), (19, 14)] [1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18] [1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18] c5_6 = true := rfl

private def c5_7 : Cert :=
  decode [21168827531516, 20088530993360, 10307249381576779, 20088579227880, 20131256271640, 20037039620568, 28818376092553415, 28211698172170311, 20130723594488, 9729482898278471,
  17903383218240, 20054037233724, 21098297491512, 21098565926964, 21099102797868, 21099371233320, 19913964783652, 21099908104224, 21100444975128, 21134536278036, 21151716147216,
  17921900740620, 19021412368392, 1077314, 19006249566276, 17903383218240, 55238593675324, 20033686997048, 20016507127860, 19982147389484, 19964967520296, 19913964783652,
  19913696348192, 21100444909592, 21134536146964, 55314829344784, 17921900478476, 19021412040712, 1077310, 19031616716868, 21101724237888, 16803871590460, 21101732626488,
  14604848334900, 21099102797868, 21099371233320, 21099639668772, 21099908104224, 21100444909592, 21134536146964, 21151715950608, 17921900478476, 21754886029320, 1077302,
  19031738351864, 9729482898278471, 21101724237888, 21168896016636, 8605205482440767, 21101732626488, 21101736820788, 21099102797868, 21099371233320, 21099639668772, 21099908104224,
  21100444975128, 21134536146964, 21151715950608, 17921900478476, 19021412040712, 1077298, 21101720043588, 18971489337572, 9166532978411587, 21168896016636, 8605205482440767,
  21101732626488, 21101736820788, 21186075885740, 6351782440601647, 21099371233320, 21099639668772, 21099908104224, 21100444909592, 21134536278036, 21151715950608, 17921900478476,
  19021412040712, 1077294, 21101720043588, 17903384723520, 21168896016636, 8605205482440767, 21101732626488, 21101736820788, 21101745209388, 21168895754488, 10804095795333163,
  21099639668772, 21099908104224, 21100444909592, 21134536146964, 21151716147216, 17921900478476, 19021412040712, 1077290, 19002892091460, 17903384723520, 21168896016636,
  8605205482440767, 18937125404900, 10804087339616315, 21101736820788, 21101745209388, 21101749403688, 21186075885744, 21745765515432, 10804097909264423, 21099908104224,
  21100444909592, 21134536146964, 21151715950608, 17921906769932, 19021412040712, 1077286, 21101720043588, 21101724237888, 21771663245496, 8508337059530815, 21101732626488,
  21771778588844, 10804089253267511, 21101745209388, 21101749403688, 21101753597988, 21771667439788, 10804100023191587, 21100444909592, 21134536146964, 21151715950608,
  17921900478476, 21771533221896, 1077282, 21101720043588, 21101724237888, 21101770244504, 16772728357168, 21168896016636, 26522870860486719, 21101732626488, 21101736820788,
  21101745209388, 21101749403688, 21101753597988, 21101757792288, 21100444909592, 21134536146964, 21151715950608, 17921900478476, 19021412040712, 1077278, 21134536278420,
  18954707927268, 10870086592104843, 56337673486664, 21151716147524, 17921900740852, 21101720043752, 28884485101596699, 17923485925620, 19023024750760, 28871497120485395,
  20122928480528, 26522841869453707, 20121703940420, 20121999442164, 28317207968618511, 20071237878004, 28316314615416843, 20120925700100, 1081345]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_7 : checkCert 20 5 [(7, 0), (12, 19), (0, 5), (19, 14)] [1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18] [1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18] c5_7 = true := rfl

private def c5_8 : Cert :=
  decode [21183228674220, 10206097869637707, 21082455671508, 20019815711272, 28809580033085647, 56104936669516, 56268442568972, 28321397709213883, 20094082154660, 28320160758634567,
  19003163215940, 17903607552064, 20051134775356, 20033955364920, 21081386123316, 21081654558768, 21082191429672, 21082459865124, 21082996736028, 21117088038936, 21134267908116,
  21151447777296, 17921632370700, 19021143998472, 1077314, 19006249566276, 56268174655832, 28321650038540355, 55238593675324, 19006249566436, 10257385146812475, 19006249566436,
  10248589053790263, 19006249566436, 10239792960768051, 20131384197372, 10222200707614763, 21082459930660, 20130994127016, 10794494295279647, 21117087907864, 21134267711508,
  55314829344784, 17921632043020, 19021143605256, 1077310, 19031616716868, 21084544434240, 16772417978672, 29152354695645247, 21084552822840, 21746036048044, 7477819752843319,
  21081654558768, 21082191429672, 21082459865124, 21082996736028, 21117088038936, 21134267711508, 21151447515152, 17921632043020, 19021143605256, 1077302, 19003163215940,
  21084544434240, 21168627646716, 8603719423756351, 21084552822840, 21084557017140, 21168627646716, 21746033950888, 10239792826552371, 21082191429672, 21082459865124, 21082996736028,
  21117087907864, 21134267908116, 21151447515152, 17921632043020, 19021143605256, 1077298, 21084540239940, 17903651586112, 21168627646716, 8603719423756351, 21084552822840,
  21084557017140, 21084561211440, 21082191429672, 21082459865124, 21082996736028, 21117087907864, 21134267711508, 21151447777296, 17921632043020, 19021143605256, 1077294,
  21084540239940, 21084544434240, 21168627646716, 8603719423756351, 21084552822840, 21084557017140, 21084561211440, 21170512658684, 21185807515824, 10222200707616811, 21082459865124,
  21082996736028, 21117087907864, 21134267711508, 21151447515152, 17921632370700, 19021143605256, 1077290, 21084540239940, 21084544434240, 18954261233892, 8517133117950015,
  15535513993272, 21084557017140, 21084561211440, 21084569600040, 21185807515824, 10795301816240167, 21082996736028, 21117087907864, 21134267711508, 21151447515152, 17921632043020,
  19021143998472, 1077286, 21084540239940, 21084544434240, 21168627646716, 8517268174538815, 21084552822840, 14436002365492, 21084561211440, 21084569600040, 21084573794340,
  21082996736028, 21117087907864, 21134267711508, 21151447515152, 17921632043020, 19021143605256, 1077282, 21084540239940, 21084544434240, 21168627646716, 8517268174538815,
  21084552822840, 21084557017140, 21745763418280, 10795295341283379, 21084569600040, 21084573794340, 21745763418280, 10794494329882655, 21117088038936, 21134267908116,
  21151447777296, 17921632370700, 19021143998472, 1077278, 21084548630920, 21153297203524, 21170477334776, 17923481731316, 21202920276200, 19022993293476, 28884485101596699,
  19023024685220, 28871497120483347, 20122907509128, 20122907509060, 19006082252964, 28317207968618511, 20088445010084, 28317207968614411, 20122639073284, 1081345]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_8 : checkCert 20 5 [(8, 0), (11, 19), (0, 5), (19, 14)] [1, 2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 16, 17, 18] [1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18] c5_8 = true := rfl

private def c5_9_1 : Cert :=
  decode [20122634878976]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_9_1 : checkCert 20 5 [(1, 1), (18, 18), (9, 0), (10, 19), (0, 5), (19, 14)] [2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17] [2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17] c5_9_1 = true := rfl

private def c5_9_2 : Cert :=
  decode [55307046813696]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_9_2 : checkCert 20 5 [(1, 2), (18, 17), (9, 0), (10, 19), (0, 5), (19, 14)] [2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17] [1, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 18] c5_9_2 = true := rfl

private def c5_9_3 : Cert :=
  decode [16652469272968, 20121695551812, 28317207968616451]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_9_3 : checkCert 20 5 [(1, 3), (18, 16), (9, 0), (10, 19), (0, 5), (19, 14)] [2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17] [1, 2, 4, 6, 7, 8, 9, 10, 11, 12, 13, 15, 17, 18] c5_9_3 = true := rfl

private def c5_9_6 : Cert :=
  decode [56389642813440]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_9_6 : checkCert 20 5 [(1, 4), (18, 15), (9, 0), (10, 19), (0, 5), (19, 14)] [2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17] [1, 2, 3, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18] c5_9_6 = true := rfl

private def c5_9_7 : Cert :=
  decode [18954707927268, 21230501560488, 10870086592106891, 17923477537012, 18851226058984, 19023024750760, 19031614619812, 28884485101594627]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_9_7 : checkCert 20 5 [(1, 6), (18, 13), (9, 0), (10, 19), (0, 5), (19, 14)] [2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17] [1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 15, 16, 17, 18] c5_9_7 = true := rfl

private def c5_9_15 : Cert :=
  decode [18851626614852, 21202656100416, 21170473206012, 8526064267561023, 21202664489016, 21202668683316, 21754053460220, 21745763418280, 6837214507962419, 21202677071916,
  21202689654816, 21745763418280, 10856049766565919, 21118933401624, 21136113205268, 21153293008912, 17923477536780, 19022989099016, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_9_15 : checkCert 20 5 [(1, 7), (18, 12), (9, 0), (10, 19), (0, 5), (19, 14)] [2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17] [1, 2, 3, 4, 6, 8, 9, 10, 11, 13, 15, 16, 17, 18] c5_9_15 = true := rfl

private def c5_9_34 : Cert :=
  decode [21067360436292, 21067364630592, 56956175843580, 8526064267561023, 21067373019192, 21170472812796, 18917527781604, 7400164427829303, 21067381407792, 21067385602092,
  21185509720248, 21746300289192, 5139433364918307, 21099639799836, 21116819669016, 21133999538196, 21151179407376, 17921364000780, 21771533221896, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_9_34 : checkCert 20 5 [(1, 8), (18, 11), (9, 0), (10, 19), (0, 5), (19, 14)] [2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17] [1, 2, 3, 4, 6, 7, 9, 10, 12, 13, 15, 16, 17, 18] c5_9_34 = true := rfl

private def c5_9_54 : Cert :=
  decode [18851230253124, 21067364630592, 21168359276796, 8525928976091199, 50840146805124, 10786495153571899, 21067377213492, 21067381407792, 21067385602092, 21065548496928,
  21099639799836, 21116819472408, 21133999276052, 21151179079696, 17921363607564, 19020875169800, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_9_54 : checkCert 20 5 [(1, 9), (18, 10), (9, 0), (10, 19), (0, 5), (19, 14)] [2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17] [1, 2, 3, 4, 6, 7, 8, 11, 12, 13, 15, 16, 17, 18] c5_9_54 = true := rfl

private def c5_9_71 : Cert :=
  decode [21067360436292, 21067364630592, 51836551957024, 16738104443348, 21133999538584, 21168359276796, 26540465998274623, 21067373019192, 21067377213492, 21067381407792,
  21067385602092, 21065548496928, 21099639799836, 21116819472408, 21133999276052, 21151179079696, 17921363607564, 19020881461256, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_9_71 : checkCert 20 5 [(1, 10), (18, 9), (9, 0), (10, 19), (0, 5), (19, 14)] [2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17] [1, 2, 3, 4, 6, 7, 8, 11, 12, 13, 15, 16, 17, 18] c5_9_71 = true := rfl

private def c5_9_90 : Cert :=
  decode [19003433156676, 17837573997012, 9166806782576707, 21168359276796, 8603856862709823, 21067373019192, 21067377213492, 21067381407792, 21188088823980, 5165821643982895,
  21065548496928, 21099639799836, 21116819472408, 21133999276052, 21151179079696, 17921364000780, 19020875169800, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_9_90 : checkCert 20 5 [(1, 11), (18, 8), (9, 0), (10, 19), (0, 5), (19, 14)] [2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17] [1, 2, 3, 4, 6, 7, 9, 10, 12, 13, 15, 16, 17, 18] c5_9_90 = true := rfl

private def c5_9_108 : Cert :=
  decode [19003433156676, 21067364630592, 21168359276796, 8603856862709823, 21067373019192, 21067377213492, 21746033950888, 6915007204821043, 21064743190572, 21065548496928,
  21099639799836, 21116819472408, 21133999276052, 21151179407376, 17921363607564, 19020875169800, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_9_108 : checkCert 20 5 [(1, 12), (18, 7), (9, 0), (10, 19), (0, 5), (19, 14)] [2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17] [1, 2, 3, 4, 6, 8, 9, 10, 11, 13, 15, 16, 17, 18] c5_9_108 = true := rfl

private def c5_9_125 : Cert :=
  decode [19003433156676, 17903890137716, 17889157578972, 9166807856320579, 21168359276796, 18954309468388, 8603856862711871, 21067373019192, 14605385074740, 21064474755120,
  21064743190572, 21065548496928, 21099639799836, 21116819472408, 21133999538196, 21151179079696, 17921363607564, 19020875169800, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_9_125 : checkCert 20 5 [(1, 13), (18, 6), (9, 0), (10, 19), (0, 5), (19, 14)] [2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17] [1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 15, 16, 17, 18] c5_9_125 = true := rfl

private def c5_9_144 : Cert :=
  decode [19003433156676, 17906716967380, 9166806782576707, 55238583189756, 10266318443907135, 19004731490532, 10257522553260091, 19004463120612, 10248726460237879, 19004238463204,
  10239930367215667, 21064738996452, 10213816966055983, 21065544302820, 10213404649195555, 21099635605732, 10213267210242079, 21116819472408, 21133999276052, 21151179079696,
  17921363607564, 19020875169800, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_9_144 : checkCert 20 5 [(1, 15), (18, 4), (9, 0), (10, 19), (0, 5), (19, 14)] [2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17] [1, 2, 3, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18] c5_9_144 = true := rfl

private def c5_9_167 : Cert :=
  decode [19003433156676, 17903919958080, 20051403210812, 21063937884216, 20017043867700, 21064474755120, 19982683996204, 21065548496928, 19947787520028, 21116819669016,
  21133999538196, 21151179407376, 17921364000780, 19020881461256, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_9_167 : checkCert 20 5 [(1, 16), (18, 3), (9, 0), (10, 19), (0, 5), (19, 14)] [2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17] [1, 2, 4, 6, 7, 8, 9, 10, 11, 12, 13, 15, 17, 18] c5_9_167 = true := rfl

private def c5_9_182 : Cert :=
  decode [21064743191240, 20088581325020, 10213404649196167, 21063937884632, 21133999538580, 21099639800372, 56104932475212, 56103615463728, 28725022126250191, 28321672587126787]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_9_182 : checkCert 20 5 [(1, 17), (18, 2), (9, 0), (10, 19), (0, 5), (19, 14)] [2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17] [1, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 18] c5_9_182 = true := rfl

private def c5_9_192 : Cert :=
  decode [56247066692052, 20921097257144, 19020881461416, 10214847758211075]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_9_192 : checkCert 20 5 [(1, 18), (18, 1), (9, 0), (10, 19), (0, 5), (19, 14)] [2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17] [2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17] c5_9_192 = true := rfl

private def c5_9 : Cert :=
  .C 1 (.cons 1 c5_9_1 (.cons 2 c5_9_2 (.cons 3 c5_9_3 (.cons 4 c5_9_6 (.cons 6 c5_9_7 (.cons 7 c5_9_15 (.cons 8 c5_9_34 (.cons 9 c5_9_54 (.cons 10 c5_9_71 (.cons 11 c5_9_90 (.cons
  12 c5_9_108 (.cons 13 c5_9_125 (.cons 15 c5_9_144 (.cons 16 c5_9_167 (.cons 17 c5_9_182 (.cons 18 c5_9_192 .nil))))))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_9 : checkCert 20 5 [(9, 0), (10, 19), (0, 5), (19, 14)] [1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17, 18] [1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18] c5_9 = true := by
  apply checkedC (by rfl)
  exact (checkedCCons h5_9_1 (checkedCCons h5_9_2 (checkedCCons h5_9_3 (checkedCCons h5_9_6 (checkedCCons h5_9_7 (checkedCCons h5_9_15 (checkedCCons h5_9_34 (checkedCCons h5_9_54
  (checkedCCons h5_9_71 (checkedCCons h5_9_90 (checkedCCons h5_9_108 (checkedCCons h5_9_125 (checkedCCons h5_9_144 (checkedCCons h5_9_167 (checkedCCons h5_9_182 (checkedCCons
  h5_9_192 (by rfl)))))))))))))))))

private def c5_10_1 : Cert :=
  decode [20122674724864]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_10_1 : checkCert 20 5 [(1, 1), (18, 18), (10, 0), (9, 19), (0, 5), (19, 14)] [2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17] [2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17] c5_10_1 = true := rfl

private def c5_10_2 : Cert :=
  decode [55307046813696]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_10_2 : checkCert 20 5 [(1, 2), (18, 17), (10, 0), (9, 19), (0, 5), (19, 14)] [2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17] [1, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 18] c5_10_2 = true := rfl

private def c5_10_3 : Cert :=
  decode [16669649142152, 20121691357508, 28317207968616451]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_10_3 : checkCert 20 5 [(1, 3), (18, 16), (10, 0), (9, 19), (0, 5), (19, 14)] [2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17] [1, 2, 4, 6, 7, 8, 9, 10, 11, 12, 13, 15, 17, 18] c5_10_3 = true := rfl

private def c5_10_6 : Cert :=
  decode [56389642813440]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_10_6 : checkCert 20 5 [(1, 4), (18, 15), (10, 0), (9, 19), (0, 5), (19, 14)] [2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17] [1, 2, 3, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18] c5_10_6 = true := rfl

private def c5_10_7 : Cert :=
  decode [21153288814916, 17769161097528, 17923473342708, 18868405928168, 18934977921496, 21136109011348, 27675228503019751, 19022984904868, 28884485101596675]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_10_7 : checkCert 20 5 [(1, 6), (18, 13), (10, 0), (9, 19), (0, 5), (19, 14)] [2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17] [1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 15, 16, 17, 18] c5_10_7 = true := rfl

private def c5_10_16 : Cert :=
  decode [18868806484036, 17835464262100, 9097810280450115, 18952155693284, 21745763418280, 10855624666517567, 17835464393012, 21170512658684, 7971910440718395, 21745763418280,
  10855628961482807, 21745763418280, 10855631108966451, 21170464882940, 21745763418284, 5728906820718639, 21745763418284, 10855910213683235, 21745763418280, 10856047619082271,
  21118929207320, 21136109010964, 21153288814608, 17923473342476, 19022984904712, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_10_16 : checkCert 20 5 [(1, 7), (18, 12), (10, 0), (9, 19), (0, 5), (19, 14)] [2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17] [1, 2, 3, 4, 6, 8, 9, 10, 11, 13, 15, 16, 17, 18] c5_10_16 = true := rfl

private def c5_10_42 : Cert :=
  decode [18868410122308, 17768896856128, 16669385228348, 15569873600568, 14470361972788, 13370850345008, 11189006958636, 21771533222060, 10855910213683235, 11309484146716,
  21118929207320, 21136109010964, 21153288814608, 17923473342476, 21771533221896, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_10_42 : checkCert 20 5 [(1, 8), (18, 11), (10, 0), (9, 19), (0, 5), (19, 14)] [2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17] [1, 2, 3, 4, 6, 7, 9, 10, 12, 13, 15, 16, 17, 18] c5_10_42 = true := rfl

private def c5_10_58 : Cert :=
  decode [18868408483908, 17768896856128, 16669385228348, 15569873600568, 14470361972788, 13370850345008, 11189006958636, 11306581688352, 11309484146716, 11309479952408,
  21186612428976, 10820470359197719, 21150910646288, 11309467369484, 19020613025800, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_10_58 : checkCert 20 5 [(1, 9), (18, 10), (10, 0), (9, 19), (0, 5), (19, 14)] [2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17] [1, 2, 3, 4, 6, 7, 8, 11, 12, 13, 15, 16, 17, 18] c5_10_58 = true := rfl

private def c5_10_74 : Cert :=
  decode [18868410122308, 17768896856128, 16669385228348, 15569873600568, 14470361972788, 13370850345008, 11189006958636, 11306581688352, 11309484146716, 21116551036952,
  21133730840596, 21150910644240, 17921095172108, 19020606734344, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_10_74 : checkCert 20 5 [(1, 10), (18, 9), (10, 0), (9, 19), (0, 5), (19, 14)] [2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17] [1, 2, 3, 4, 6, 7, 8, 11, 12, 13, 15, 16, 17, 18] c5_10_74 = true := rfl

private def c5_10_89 : Cert :=
  decode [18868408483908, 17768896856128, 16669385228348, 15569873600568, 14470361972788, 13370850345008, 19003701592292, 21185270841528, 10777705402339375, 11306581688352,
  11309484146716, 21116551036952, 21133730840596, 21150910644240, 17921095172108, 19020613025800, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_10_89 : checkCert 20 5 [(1, 11), (18, 8), (10, 0), (9, 19), (0, 5), (19, 14)] [2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17] [1, 2, 3, 4, 6, 7, 9, 10, 12, 13, 15, 16, 17, 18] c5_10_89 = true := rfl

private def c5_10_106 : Cert :=
  decode [19003701592132, 17904188325952, 16804676698172, 15705165070392, 14605653442612, 21168091037948, 21746033950888, 10240067704459315, 19966041063468, 19965235757088,
  19968138215452, 21116551036952, 21133730840596, 21150910644240, 19968121438220, 19020606734344, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_10_106 : checkCert 20 5 [(1, 12), (18, 7), (10, 0), (9, 19), (0, 5), (19, 14)] [2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17] [1, 2, 3, 4, 6, 8, 9, 10, 11, 13, 15, 16, 17, 18] c5_10_106 = true := rfl

private def c5_10_123 : Cert :=
  decode [19003701592132, 17904188325952, 16804676698172, 15705165070392, 21168091103484, 19004467052772, 10248863763927095, 20000132366384, 19966041063468, 19965235757088,
  19968138215452, 21116551036952, 21133730840596, 20034492105172, 21150906450116, 10829266250895379, 17921095172108, 19020606734344, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_10_123 : checkCert 20 5 [(1, 13), (18, 6), (10, 0), (9, 19), (0, 5), (19, 14)] [2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17] [1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 15, 16, 17, 18] c5_10_123 = true := rfl

private def c5_10_142 : Cert :=
  decode [19003701592132, 17904188325952, 55238583189756, 10266455882860607, 20034492104760, 20017312235572, 20000132366384, 19966041063468, 19965235757088, 19968138215452,
  19968134021144, 21133730840596, 21150910644240, 17921095172108, 19020606734344, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_10_142 : checkCert 20 5 [(1, 15), (18, 4), (10, 0), (9, 19), (0, 5), (19, 14)] [2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17] [1, 2, 3, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18] c5_10_142 = true := rfl

private def c5_10_158 : Cert :=
  decode [19003701592132, 20069887443412, 10276557545277507, 20051671646268, 20034492104760, 20017312235572, 20000132366384, 19966040997932, 19965235757088, 19968138215452,
  19968134021144, 19968129826836, 55152527082172, 56336088433216, 28843667981602835, 19968121438220, 19020613025800, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_10_158 : checkCert 20 5 [(1, 16), (18, 3), (10, 0), (9, 19), (0, 5), (19, 14)] [2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17] [1, 2, 4, 6, 7, 8, 9, 10, 11, 12, 13, 15, 17, 18] c5_10_158 = true := rfl

private def c5_10_176 : Cert :=
  decode [19966041064136, 19965235757700, 20054183838088, 21153058521412, 28237836167680207, 19966041064136, 28321463207463091, 28320435636543491]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_10_176 : checkCert 20 5 [(1, 17), (18, 2), (10, 0), (9, 19), (0, 5), (19, 14)] [2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17] [1, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 18] c5_10_176 = true := rfl

private def c5_10_184 : Cert :=
  decode [19966309499508, 19967651676368, 10223695356236483, 20051671974276, 56233741126044, 28238102455650643, 21188088823984, 10574387825608991, 20671721834744, 19968180158656,
  28312859583721475]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_10_184 : checkCert 20 5 [(1, 18), (18, 1), (10, 0), (9, 19), (0, 5), (19, 14)] [2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17] [2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17] c5_10_184 = true := rfl

private def c5_10 : Cert :=
  .C 1 (.cons 1 c5_10_1 (.cons 2 c5_10_2 (.cons 3 c5_10_3 (.cons 4 c5_10_6 (.cons 6 c5_10_7 (.cons 7 c5_10_16 (.cons 8 c5_10_42 (.cons 9 c5_10_58 (.cons 10 c5_10_74 (.cons 11
  c5_10_89 (.cons 12 c5_10_106 (.cons 13 c5_10_123 (.cons 15 c5_10_142 (.cons 16 c5_10_158 (.cons 17 c5_10_176 (.cons 18 c5_10_184 .nil))))))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_10 : checkCert 20 5 [(10, 0), (9, 19), (0, 5), (19, 14)] [1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17, 18] [1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18] c5_10 = true := by
  apply checkedC (by rfl)
  exact (checkedCCons h5_10_1 (checkedCCons h5_10_2 (checkedCCons h5_10_3 (checkedCCons h5_10_6 (checkedCCons h5_10_7 (checkedCCons h5_10_16 (checkedCCons h5_10_42 (checkedCCons h5_10_58
  (checkedCCons h5_10_74 (checkedCCons h5_10_89 (checkedCCons h5_10_106 (checkedCCons h5_10_123 (checkedCCons h5_10_142 (checkedCCons h5_10_158 (checkedCCons h5_10_176 (checkedCCons
  h5_10_184 (by rfl)))))))))))))))))

private def c5_11 : Cert :=
  decode [19985336895560, 20017580605992, 20130719400120, 9174548964444407, 20051940344200, 21153058586948, 28246632227147983, 28246890999978055, 55219132563924, 19985309630868,
  20069120213300, 19985301242100, 19003968323816, 55272951316708, 20086300082396, 19985309630868, 17923200712948, 28861119741300915, 55169732051112, 19020311038116,
  28320574149251139, 19003968323652, 17904456695872, 55238593675324, 20034760474680, 20017580605492, 19983489302576, 19982952431656, 19982683996196, 19985318019100, 21116282601496,
  19985309630484, 55315735314448, 17920826736652, 19020338298888, 1077310, 19003968323652, 17904456695872, 16804945068092, 15705433440312, 21167822536956, 19031616717028,
  10249001202880567, 19983489302576, 19982952431656, 19982683996196, 19985318019100, 21116282601496, 21133462405140, 21150642208784, 19985301241868, 19020338298888, 1077302,
  18885588287556, 17786076659776, 16686565031996, 15587053404216, 14487541776436, 21746033950888, 6300517576738867, 12406630121512, 12406361686052, 12408995708956, 21116282601496,
  21133462405140, 21150642208784, 17920826736652, 19020299046920, 1077298, 18885588287556, 17786076659776, 16686565031996, 15587053404216, 14487541776436, 12305698390064,
  12406630121512, 12406361686052, 12408995708956, 21116282601496, 21133462405140, 21150642208784, 17920826736652, 19020338298888, 1077294, 18885588287556, 17786076659776,
  16686565031996, 15587053404216, 14487541776436, 12305698390064, 21185002406064, 6282925390694443, 12406361686052, 12408995708956, 12408991514648, 12408987320340, 19022217347240,
  10829129045772307, 12408978931724, 12408974737416, 1077290, 18952424128900, 10768896424413255, 17786076659776, 16686565031996, 15587053404216, 14487541776436, 12305698390064,
  12271338651688, 21187644686512, 10855770660800551, 12408995708956, 21118925013016, 21136104816660, 21153284620304, 17923469148172, 19022980710408, 1077286, 18885588287556,
  21202119360576, 16686565031996, 15587053404216, 14487541776436, 12305698390064, 12271338651688, 12254158782500, 12408995708956, 21118925013016, 21136104816660, 21153284620304,
  17923469148172, 21771533221896, 1077282, 18952424128900, 10855482965100615, 21202119360576, 21170465210620, 8543656453605439, 21202127749176, 21202131943476, 21230627389692,
  21745763418280, 6300652833607731, 21202144526376, 21202148720676, 21745763418280, 10856045471598623, 21118925013016, 21136104816660, 21153284620304, 17923469148172, 19022980710408,
  1077278, 16686829273480, 21746033950888, 10830481960470855, 56388907370700, 28869883622066487, 53107885277428, 18885852528872, 19022980712612, 28884485101596699, 21204983415192,
  10856957950822635, 28871497120483347, 16686829273480, 20121687163204, 18885852528872, 28317207968618511, 55307046813880, 28317183272552459, 20122674724868, 1081345]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_11 : checkCert 20 5 [(11, 0), (8, 19), (0, 5), (19, 14)] [1, 2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 16, 17, 18] [1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18] c5_11 = true := rfl

private def c5_12_1 : Cert :=
  decode [20122674724864]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_12_1 : checkCert 20 5 [(1, 1), (18, 18), (12, 0), (7, 19), (0, 5), (19, 14)] [2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 16, 17] [2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17] c5_12_1 = true := rfl

private def c5_12_2 : Cert :=
  decode [20119519234360, 28317207968614403]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_12_2 : checkCert 20 5 [(1, 2), (18, 17), (12, 0), (7, 19), (0, 5), (19, 14)] [2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 16, 17] [1, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 18] c5_12_2 = true := rfl

private def c5_12_4 : Cert :=
  decode [16704008880520, 20121682968900, 20119519232312, 28317207968618499]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_12_4 : checkCert 20 5 [(1, 3), (18, 16), (12, 0), (7, 19), (0, 5), (19, 14)] [2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 16, 17] [1, 2, 4, 6, 7, 8, 9, 10, 11, 12, 13, 15, 17, 18] c5_12_4 = true := rfl

private def c5_12_8 : Cert :=
  decode [21201850992952, 18969874530616, 28871493899258087, 28871497120485379]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_12_8 : checkCert 20 5 [(1, 4), (18, 15), (12, 0), (7, 19), (0, 5), (19, 14)] [2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 16, 17] [1, 2, 3, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18] c5_12_8 = true := rfl

private def c5_12_12 : Cert :=
  decode [21201846796356, 21187623911600, 9115268248766531, 21201855187004, 21187632300204, 10855352002152507, 21201863575604, 21201871964204, 16701593158020, 10870086592104491,
  21202673076260, 21202941511712, 21203477987352, 21136100622356, 21153280426000, 17923464953868, 19022976516104, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_12_12 : checkCert 20 5 [(1, 6), (18, 13), (12, 0), (7, 19), (0, 5), (19, 14)] [2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 16, 17] [1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 15, 16, 17, 18] c5_12_12 = true := rfl

private def c5_12_30 : Cert :=
  decode [21201846796356, 21187623911596, 9115268248766531, 21167495448828, 8552452546627647, 21187632300204, 10855352002152507, 21745763418280, 10855354150684727, 21187644883116,
  10855358444603439, 13371114586284, 10855360592087083, 21187653075116, 10855768613980199, 21187657466028, 10855906052933667, 21186344255660, 10812887660496923, 21186612428972,
  10821683753519127, 17803521229108, 26626752163874835, 21170512593068, 9176840899921935, 19022977171464, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_12_30 : checkCert 20 5 [(1, 7), (18, 12), (12, 0), (7, 19), (0, 5), (19, 14)] [2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 16, 17] [1, 2, 3, 4, 6, 8, 9, 10, 11, 13, 15, 16, 17, 18] c5_12_30 = true := rfl

private def c5_12_57 : Cert :=
  decode [21201846796356, 19572509966504, 9115268248766531, 21771793268988, 8552452546627647, 21187632300204, 10855352002152507, 21771667439788, 10855354150684727, 21771667439788,
  10855358444603439, 17801104785716, 10855360524978219, 21771667439788, 10855768613980199, 21771667439788, 10855905918715939, 21118920818712, 21136100622356, 21153280426000,
  17923464953868, 21771533221896, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_12_57 : checkCert 20 5 [(1, 8), (18, 11), (12, 0), (7, 19), (0, 5), (19, 14)] [2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 16, 17] [1, 2, 3, 4, 6, 7, 9, 10, 12, 13, 15, 16, 17, 18] c5_12_57 = true := rfl

private def c5_12_80 : Cert :=
  decode [18902765666372, 17803258298432, 18952692564196, 21187640885424, 10760104660963391, 17836007424308, 21170460819708, 7989367335292987, 21170460819708, 18902765666532,
  6872263555026999, 21187640623276, 10855358444603439, 17803258298676, 10855360524978219, 18902765666532, 21187640492208, 10855768513318951, 21187640426668, 10795295340234787,
  21118920818712, 21136100622356, 21153280426000, 17923464953868, 19022976516104, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_12_80 : checkCert 20 5 [(1, 9), (18, 10), (12, 0), (7, 19), (0, 5), (19, 14)] [2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 16, 17] [1, 2, 3, 4, 6, 7, 8, 11, 12, 13, 15, 16, 17, 18] c5_12_80 = true := rfl

private def c5_12_106 : Cert :=
  decode [21015821025348, 21015825221696, 21167495448828, 8552317255157823, 21187632300204, 10760106807396411, 17803258298676, 10760108955928631, 21187640623276, 10760113249847343,
  17803258298676, 10855360524978219, 21185539145900, 10785011175262247, 21187640426668, 10795295340234787, 21118920818712, 21136100622356, 21153280426000, 17923464953868,
  19022976516104, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_12_106 : checkCert 20 5 [(1, 10), (18, 9), (12, 0), (7, 19), (0, 5), (19, 14)] [2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 16, 17] [1, 2, 3, 4, 6, 7, 8, 11, 12, 13, 15, 16, 17, 18] c5_12_106 = true := rfl

private def c5_12_128 : Cert :=
  decode [21015821025348, 18969878724836, 9115268248766531, 18952692564196, 16703736250552, 8551959803990079, 21187632300204, 10760106807396411, 13422389756076, 6872263589627959,
  21184692095148, 6854671403583535, 13506141814956, 10758897774102571, 21185493008556, 10785011175262247, 21185807777964, 10793807268284451, 21186298118316, 10811399454328859,
  21186612428972, 10820195547351063, 17803258298676, 26626752163874835, 18902769860836, 9175329071433743, 19020070518792, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_12_128 : checkCert 20 5 [(1, 11), (18, 8), (12, 0), (7, 19), (0, 5), (19, 14)] [2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 16, 17] [1, 2, 3, 4, 6, 7, 9, 10, 12, 13, 15, 16, 17, 18] c5_12_128 = true := rfl

private def c5_12_156 : Cert :=
  decode [18902768093252, 17887540740320, 9115268248766531, 21167554363644, 8552317255157823, 21746033950888, 7989367403448379, 21746033950888, 6872263589627959, 21184733970604,
  10758760335149103, 17803218714932, 10758897706993707, 21185493008556, 10785011175262247, 21184733773996, 10793807134066723, 21116014166040, 21133193969684, 21150373773328,
  17920558301196, 19020069863432, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_12_156 : checkCert 20 5 [(1, 12), (18, 7), (12, 0), (7, 19), (0, 5), (19, 14)] [2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 16, 17] [1, 2, 3, 4, 6, 8, 9, 10, 11, 13, 15, 16, 17, 18] c5_12_156 = true := rfl

private def c5_12_179 : Cert :=
  decode [19031616716868, 21187623911596, 10760102512429123, 16703744837692, 15604233209912, 13422389823540, 13506410121260, 13506141685800, 13505873250340, 13505604814880,
  21116014166040, 21133193969684, 21150373773328, 17920558301196, 21754886029320, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_12_179 : checkCert 20 5 [(1, 13), (18, 6), (12, 0), (7, 19), (0, 5), (19, 14)] [2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 16, 17] [1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 15, 16, 17, 18] c5_12_179 = true := rfl

private def c5_12_195 : Cert :=
  decode [19006249566276, 17904725067840, 55238593675324, 20035028846648, 20000937543732, 20000400672812, 20000132237352, 19999863801892, 19999595366432, 21116014166040,
  21133193969684, 55314829344784, 17920558301196, 19020069863432, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_12_195 : checkCert 20 5 [(1, 15), (18, 4), (12, 0), (7, 19), (0, 5), (19, 14)] [2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 16, 17] [1, 2, 3, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18] c5_12_195 = true := rfl

private def c5_12_210 : Cert :=
  decode [19004236695620, 17904725067840, 20052208715836, 21012398473272, 20000937543732, 21013203779628, 20000132237352, 21064474951716, 21081654820896, 21116014559256,
  21133194428436, 56334752153908, 26626752163874835, 17920558891020, 19020070518792, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_12_210 : checkCert 20 5 [(1, 16), (18, 3), (12, 0), (7, 19), (0, 5), (19, 14)] [2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 16, 17] [1, 2, 4, 6, 7, 8, 9, 10, 11, 12, 13, 15, 17, 18] c5_12_210 = true := rfl

private def c5_12_226 : Cert :=
  decode [20002681979592, 20002681979524, 20069388190008, 55186892982476, 28255770608934915]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_12_226 : checkCert 20 5 [(1, 17), (18, 2), (12, 0), (7, 19), (0, 5), (19, 14)] [2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 16, 17] [1, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 18] c5_12_226 = true := rfl

private def c5_12_231 : Cert :=
  decode [20002681979052, 10241235936610307]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_12_231 : checkCert 20 5 [(1, 18), (18, 1), (12, 0), (7, 19), (0, 5), (19, 14)] [2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 16, 17] [2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17] c5_12_231 = true := rfl

private def c5_12 : Cert :=
  .C 1 (.cons 1 c5_12_1 (.cons 2 c5_12_2 (.cons 3 c5_12_4 (.cons 4 c5_12_8 (.cons 6 c5_12_12 (.cons 7 c5_12_30 (.cons 8 c5_12_57 (.cons 9 c5_12_80 (.cons 10 c5_12_106 (.cons 11
  c5_12_128 (.cons 12 c5_12_156 (.cons 13 c5_12_179 (.cons 15 c5_12_195 (.cons 16 c5_12_210 (.cons 17 c5_12_226 (.cons 18 c5_12_231 .nil))))))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_12 : checkCert 20 5 [(12, 0), (7, 19), (0, 5), (19, 14)] [1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18] [1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18] c5_12 = true := by
  apply checkedC (by rfl)
  exact (checkedCCons h5_12_1 (checkedCCons h5_12_2 (checkedCCons h5_12_4 (checkedCCons h5_12_8 (checkedCCons h5_12_12 (checkedCCons h5_12_30 (checkedCCons h5_12_57 (checkedCCons h5_12_80
  (checkedCCons h5_12_106 (checkedCCons h5_12_128 (checkedCCons h5_12_156 (checkedCCons h5_12_179 (checkedCCons h5_12_195 (checkedCCons h5_12_210 (checkedCCons h5_12_226
  (checkedCCons h5_12_231 (by rfl)))))))))))))))))

private def c5_13 : Cert :=
  decode [20018251565128, 18920346091628, 27700776178551495, 18919947894912, 21201578426476, 20122674724952, 27700793358426183, 17820666757908, 21771667439728, 27138595022180531,
  21201582620780, 27138243911749699, 20052476756036, 20052476952640, 16805481809980, 16720924639284, 16720924639280, 16720924639276, 16720924639272, 16719846572500, 16721134354840,
  26575512931405863, 16720924639264, 19023028945064, 10855212450318367, 16721188880408, 21201586817040, 16721188749324, 16721188880392, 1077309, 20019855556752, 14539081252980,
  20122934771804, 28860817013217467, 20018385780884, 20018385780876, 21201591009388, 21201591009376, 20122674724952, 25457779977236539, 20019832488004, 20017848909888,
  20017848909884, 14606190116916, 21746033950888, 7426417416472627, 14504721514540, 14504721514536, 14504721514532, 14504721514528, 14554646184324, 21153276821832, 14571830378800,
  21170512658684, 18918332825828, 21745763418280, 25440951217434655, 21201599397912, 21201599397904, 14504985755660, 20122674724872, 1077297, 53005068402996, 14487805886568,
  28765578260910279, 20019861848212, 14605921681536, 14539081187796, 21187636428984, 10855220972097663, 21201603592300, 20122674724952, 25730176534982703, 20019861848132,
  20017312038976, 20017312038972, 14605653246004, 14605653246000, 14605653245996, 49740635177348, 10855628960434219, 14470361776164, 14470361776160, 21202400509980, 14470626017304,
  21202400509968, 14470626017292, 20122674724872, 1077289, 20019861848132, 20017043603520, 20017043603516, 14605384810548, 14605384810544, 14605384810540, 14605384810536,
  17820436070708, 21187636297904, 10855766365835303, 14453181906976, 21202668945436, 14453446148120, 21202668947472, 20120337186828, 20122674724872, 1077285, 20019861848132,
  20016775168064, 20016775168060, 14605116375092, 14605116375088, 14605116375084, 14605116375080, 14605116375076, 14536396898772, 21771797463224, 7391233044385827, 21202937380892,
  21202937380888, 21202937380880, 14436266278924, 20122674724872, 1077281, 20019861848132, 20019677626432, 20019677626428, 14608018833460, 14608018833456, 14608018833452,
  14608018833448, 14608018833444, 14608018833440, 21745763418280, 10856041176631327, 14622023614488, 21203205816336, 14622023614476, 20122674724872, 1077277, 21136096428148,
  9124170742892855, 21169382949112, 56317293953252, 19021899301032, 20019669237908, 20019669237904, 21136096428140, 20121410404444, 20122674724952, 8049331794888727, 17820438167676,
  26627642026363191, 56334473822436, 21152739950844, 26628123363641523, 54206595727528, 20019861848212, 21150105927824, 21153276231788, 20121678774364, 20121731006552,
  26626680256743443, 18919142588640, 17920296157388, 17923460759676, 17923517382768, 25467307618738567, 54156129861800, 17920290521236, 53107967068304, 17923460759660,
  20071265140824, 27189630209110031, 54206855774460, 19022972321900, 27752512515739659, 20122674724868, 1081346]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_13 : checkCert 20 5 [(13, 0), (6, 19), (0, 5), (19, 14)] [1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18] [1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18] c5_13 = true := rfl

private def c5_14 : Cert :=
  decode [20036754671688, 54121346699332, 53022250172984, 27147391014537391, 17837616070796, 17837880180832, 27147042118703171, 20035835854992, 15655772684416, 28860677462429875,
  15656036859996, 26029665575505983, 20037035425940, 20037035425936, 21771799560304, 20122934771804, 28860681755304123, 20037041717396, 20035297149072, 55221413806220,
  21201326833772, 21201326833760, 20122674724952, 26302201686145079, 20037041717316, 20035028713536, 55221413806140, 15705701679156, 21737444016356, 21746033950888, 7989367336341555,
  15604233076780, 15604233076776, 15604233076772, 15604233076768, 56415001575728, 21230627389692, 18935512695012, 21745763418280, 7989502693875743, 15604497317912, 15656036860292,
  10857098611001363, 15604497317900, 20122674724872, 1077297, 20037041717316, 20034760278080, 55221413806140, 15705433243700, 15705433243696, 15619533898276, 21187632234680,
  10855489407553583, 15587053207592, 15587053207588, 15587053207584, 21202127945756, 15619533898276, 10870086592104475, 21202127945744, 20119796187148, 20122674724872, 1077293,
  20037041717316, 20034491842624, 55221413806140, 15705164808244, 15705164808240, 15705164808236, 15672954519856, 21170512658684, 10775940272492587, 15569873338404, 15569873338400,
  21202396381212, 15570137579544, 21202396381200, 15570137579532, 20122674724872, 1077289, 20037041717316, 20034223407168, 55221413806140, 15704896372788, 15704896372784,
  15704896372780, 15704896372776, 15672954519856, 21170512658684, 8042260025315367, 15552693469216, 21202664816668, 15552957710360, 15656036860292, 10857098611001363, 15552957710348,
  20122674724872, 1077285, 20037041717316, 20033954971712, 55221413806140, 15704627937332, 15704627937328, 15704627937324, 15704627937320, 15704627937316, 15673222955316,
  21187688267948, 10855901623750691, 21202933252124, 21202933252120, 21202933252112, 20120601495564, 20122674724872, 1077281, 15656036860012, 8015867283507591, 21151662080328,
  15673216663660, 8024663376529719, 21168841949432, 56282665844964, 21203201228908, 8033459469551843, 50874722615504, 54205790421160, 20037041717396, 15707530395764, 20122674724952,
  26024287438657567, 50840415240304, 8015865136023943, 21151930515784, 15673222955120, 8024661229046071, 21169110384888, 56299845714148, 19021626736808, 20037041717396,
  21118912430188, 20122674724952, 25952972761483291, 20037041717396, 21149837557904, 20121674580060, 20121731006552, 26626540703850515, 17923456565372, 8015858693572999,
  17922651980104, 53104390045924, 54156129861800, 20037041717396, 20071265140824, 27189490656227343, 54203985563656, 20122674724868, 1081346]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_14 : checkCert 20 5 [(14, 0), (5, 19), (0, 5), (19, 14)] [1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18] [1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18] c5_14 = true := rfl

private def c6_6_1 : Cert :=
  decode [20121194135552]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_6_1 : checkCert 20 6 [(1, 1), (18, 18), (6, 0), (13, 19), (0, 6), (19, 13)] [2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17] [2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17] c6_6_1 = true := rfl

private def c6_6_2 : Cert :=
  decode [20019660851512, 20071269335284, 28316452054372355]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_6_2 : checkCert 20 6 [(1, 2), (18, 17), (6, 0), (13, 19), (0, 6), (19, 13)] [2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17] [1, 3, 4, 5, 7, 8, 9, 10, 11, 12, 14, 15, 16, 18] c6_6_2 = true := rfl

private def c6_6_5 : Cert :=
  decode [20121198330104, 28317207968614403]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_6_5 : checkCert 20 6 [(1, 3), (18, 16), (6, 0), (13, 19), (0, 6), (19, 13)] [2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17] [1, 2, 4, 5, 7, 8, 9, 10, 11, 12, 14, 15, 17, 18] c6_6_5 = true := rfl

private def c6_6_7 : Cert :=
  decode [15721266741720, 20121175523732, 20121180438840, 17906605818100, 28316442491359563, 19006090248356, 28317343260090371]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_6_7 : checkCert 20 6 [(1, 4), (18, 15), (6, 0), (13, 19), (0, 6), (19, 13)] [2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17] [1, 2, 3, 5, 7, 8, 9, 10, 11, 12, 14, 16, 17, 18] c6_6_7 = true := rfl

private def c6_6_14 : Cert :=
  decode [21205247656248, 21205247656180, 25502377839694235, 14624917686664, 16721188882756, 21205264433560, 18954572333436, 28320847953400043, 18920212138148, 28871497120491523]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_6_14 : checkCert 20 6 [(1, 5), (18, 14), (6, 0), (13, 19), (0, 6), (19, 13)] [2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17] [1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 15, 16, 17, 18] c6_6_14 = true := rfl

private def c6_6_24 : Cert :=
  decode [21202114839236, 18954571743620, 10812877090852935, 14624913492032, 14624917686332, 17837880836404, 15673217319216, 21230627389692, 21230098907384, 18937391743204,
  18937392464096, 15690397188316, 21186343993516, 21188088758440, 7487960002873403, 16704009470340, 56337648320892, 56414995284304, 21118161518920, 18902765666532, 18903032725724,
  21187640295600, 21188088758440, 28884474364182579, 14624934463532, 14624938657832, 14624942852132, 14624947046432, 21118941855772, 21117893148692, 16822657351696, 17922168913932,
  18920193265672, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_6_24 : checkCert 20 6 [(1, 7), (18, 12), (6, 0), (13, 19), (0, 6), (19, 13)] [2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17] [1, 2, 3, 4, 5, 8, 9, 10, 11, 14, 15, 16, 17, 18] c6_6_24 = true := rfl

private def c6_6_58 : Cert :=
  decode [21169164189944, 21186343993516, 5799112389694235, 15724437635544, 21117893149076, 16822657352004, 17923460759864, 21230098907380, 21230631584148, 27754165002307807,
  49809050699952, 28827294625708683, 13525414511224, 21117356409396, 17923460759864, 19022972322024, 28884485101596675]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_6_58 : checkCert 20 6 [(1, 8), (18, 11), (6, 0), (13, 19), (0, 6), (19, 13)] [2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17] [1, 2, 3, 4, 5, 7, 9, 10, 12, 14, 15, 16, 17, 18] c6_6_58 = true := rfl

private def c6_6_75 : Cert :=
  decode [19006060888132, 17906549325888, 16807037763644, 15707526201400, 13508503076912, 21117893149080, 21187644489908, 10812889774428207, 21169164189944, 21186343993516,
  5790453735624747, 21169164189944, 21186343993516, 10812894002286631, 21117893149080, 21185807384756, 10301067111698467, 21117356408860, 21117893148692, 16822653157552,
  3538649762236435, 17922168913932, 19021680476168, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_6_75 : checkCert 20 6 [(1, 9), (18, 10), (6, 0), (13, 19), (0, 6), (19, 13)] [2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17] [1, 2, 3, 4, 5, 7, 8, 11, 12, 14, 15, 16, 17, 18] c6_6_75 = true := rfl

private def c6_6_99 : Cert :=
  decode [19006060888132, 17906549325888, 16807037763644, 15707526201400, 13508503076912, 21117893149080, 21187644489908, 10812889774428207, 21169164189944, 21186343993516,
  10223684618817579, 21169164189944, 21186343993516, 10811811670528039, 21117893149080, 21185807384756, 10301067111698467, 21117356408860, 21117888954548, 7443381467744279,
  16822657351696, 17922168913932, 19021680476168, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_6_99 : checkCert 20 6 [(1, 10), (18, 9), (6, 0), (13, 19), (0, 6), (19, 13)] [2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17] [1, 2, 3, 4, 5, 7, 8, 11, 12, 14, 15, 16, 17, 18] c6_6_99 = true := rfl

private def c6_6_123 : Cert :=
  decode [19006060888132, 17906549325888, 16807037763644, 15707526201400, 13508503076912, 21117893149080, 21118698848436, 10812889774428207, 21169164189944, 21186343993516,
  10223684618817579, 21169164189944, 21186343993516, 10811811670528039, 15069878956064, 21117356408860, 21117893148692, 16822657351696, 17922168913932, 19021680476168, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_6_123 : checkCert 20 6 [(1, 11), (18, 8), (6, 0), (13, 19), (0, 6), (19, 13)] [2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17] [1, 2, 3, 4, 5, 7, 9, 10, 12, 14, 15, 16, 17, 18] c6_6_123 = true := rfl

private def c6_6_144 : Cert :=
  decode [19006060888132, 17906549325888, 16807037763644, 15707526201400, 20002493628464, 19981879019564, 19964699150376, 19947519281188, 19896516544544, 16807042548100,
  56956161163644, 56301715915088, 21118136353096, 19031880958180, 19006065803484, 21186075820208, 19581636772008, 29161551294382111, 21117893148692, 16822657351696, 17922168913932,
  19021680476168, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_6_144 : checkCert 20 6 [(1, 12), (18, 7), (6, 0), (13, 19), (0, 6), (19, 13)] [2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17] [1, 2, 3, 4, 5, 8, 9, 10, 11, 14, 15, 16, 17, 18] c6_6_144 = true := rfl

private def c6_6_167 : Cert :=
  decode [19006249566276, 17906737938496, 16807037763644, 20036853235768, 20002493628464, 19981879019564, 19964699150376, 19947519281188, 19896516544544, 20036857954772,
  20036857954768, 20054037823872, 21151716081996, 20071401455924, 20071217692972, 21168895951104, 21169139024120, 20088397562064, 28321672587135007, 14537854429204, 19899406419984,
  19899402225676, 18920193265672, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_6_167 : checkCert 20 6 [(1, 14), (18, 5), (6, 0), (13, 19), (0, 6), (19, 13)] [2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17] [1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 15, 16, 17, 18] c6_6_167 = true := rfl

private def c6_6_191 : Cert :=
  decode [19006060888132, 17906549325888, 55238593675324, 20036853235768, 20002493628464, 19981879019564, 19964699150376, 19947519281188, 19896516544544, 21117356408860,
  21117893148692, 16822657351696, 17922168913932, 19021680476168, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_6_191 : checkCert 20 6 [(1, 15), (18, 4), (6, 0), (13, 19), (0, 6), (19, 13)] [2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17] [1, 2, 3, 5, 7, 8, 9, 10, 11, 12, 14, 16, 17, 18] c6_6_191 = true := rfl

private def c6_6_206 : Cert :=
  decode [19006060888132, 20071212843072, 20054033039420, 20036853235768, 20002493628464, 19981879019564, 19964699150376, 19947519281188, 19896516544544, 21117356408860,
  21117893148692, 16822657351696, 17922168913932, 19021680476168, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_6_206 : checkCert 20 6 [(1, 16), (18, 3), (6, 0), (13, 19), (0, 6), (19, 13)] [2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17] [1, 2, 4, 5, 7, 8, 9, 10, 11, 12, 14, 15, 17, 18] c6_6_206 = true := rfl

private def c6_6_221 : Cert :=
  decode [19896516545156, 20002493629048, 20119309255368, 20670939597052, 25502248990675143, 54104584226988, 28317343260090371]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_6_221 : checkCert 20 6 [(1, 17), (18, 2), (6, 0), (13, 19), (0, 6), (19, 13)] [2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17] [1, 3, 4, 5, 7, 8, 9, 10, 11, 12, 14, 15, 16, 18] c6_6_221 = true := rfl

private def c6_6_228 : Cert :=
  decode [20122886537216]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_6_228 : checkCert 20 6 [(1, 18), (18, 1), (6, 0), (13, 19), (0, 6), (19, 13)] [2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17] [2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17] c6_6_228 = true := rfl

private def c6_6 : Cert :=
  .C 1 (.cons 1 c6_6_1 (.cons 2 c6_6_2 (.cons 3 c6_6_5 (.cons 4 c6_6_7 (.cons 5 c6_6_14 (.cons 7 c6_6_24 (.cons 8 c6_6_58 (.cons 9 c6_6_75 (.cons 10 c6_6_99 (.cons 11 c6_6_123 (.cons
  12 c6_6_144 (.cons 14 c6_6_167 (.cons 15 c6_6_191 (.cons 16 c6_6_206 (.cons 17 c6_6_221 (.cons 18 c6_6_228 .nil))))))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_6 : checkCert 20 6 [(6, 0), (13, 19), (0, 6), (19, 13)] [1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18] [1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18] c6_6 = true := by
  apply checkedC (by rfl)
  exact (checkedCCons h6_6_1 (checkedCCons h6_6_2 (checkedCCons h6_6_5 (checkedCCons h6_6_7 (checkedCCons h6_6_14 (checkedCCons h6_6_24 (checkedCCons h6_6_58 (checkedCCons h6_6_75
  (checkedCCons h6_6_99 (checkedCCons h6_6_123 (checkedCCons h6_6_144 (checkedCCons h6_6_167 (checkedCCons h6_6_191 (checkedCCons h6_6_206 (checkedCCons h6_6_221 (checkedCCons
  h6_6_228 (by rfl)))))))))))))))))

private def c6_7_1 : Cert :=
  decode [20122674724864]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_7_1 : checkCert 20 6 [(1, 1), (18, 18), (7, 0), (12, 19), (0, 6), (19, 13)] [2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 16, 17] [2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17] c6_7_1 = true := rfl

private def c6_7_2 : Cert :=
  decode [20121435570580, 20088440815780, 28316314615418883]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_7_2 : checkCert 20 6 [(1, 2), (18, 17), (7, 0), (12, 19), (0, 6), (19, 13)] [2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 16, 17] [1, 3, 4, 5, 7, 8, 9, 10, 11, 12, 14, 15, 16, 18] c6_7_2 = true := rfl

private def c6_7_5 : Cert :=
  decode [20121435570580, 20088445075624, 28317207968616451]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_7_5 : checkCert 20 6 [(1, 3), (18, 16), (7, 0), (12, 19), (0, 6), (19, 13)] [2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 16, 17] [1, 2, 4, 5, 7, 8, 9, 10, 11, 12, 14, 15, 17, 18] c6_7_5 = true := rfl

private def c6_7_8 : Cert :=
  decode [20120869470680, 20121435570580, 20071238271224, 28317343260088323]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_7_8 : checkCert 20 6 [(1, 4), (18, 15), (7, 0), (12, 19), (0, 6), (19, 13)] [2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 16, 17] [1, 2, 3, 5, 7, 8, 9, 10, 11, 12, 14, 16, 17, 18] c6_7_8 = true := rfl

private def c6_7_12 : Cert :=
  decode [21203767329172, 51802487916936, 19005714792612, 28870864787212619, 16823974363460, 17923485925620, 21203188646120, 19022997487780, 28871497120495619]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_7_12 : checkCert 20 6 [(1, 5), (18, 14), (7, 0), (12, 19), (0, 6), (19, 13)] [2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 16, 17] [1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 15, 16, 17, 18] c6_7_12 = true := rfl

private def c6_7_21 : Cert :=
  decode [21101720043588, 21101724237888, 21230610612872, 26525996526078739, 56286138794480, 28884477585395775, 21101732626488, 21101736822836, 21101745209388, 21101749403688,
  21101753597988, 21101757792288, 21100444909592, 21134536146964, 16822388916240, 17921900478476, 19021412040712, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_7_21 : checkCert 20 6 [(1, 7), (18, 12), (7, 0), (12, 19), (0, 6), (19, 13)] [2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 16, 17] [1, 2, 3, 4, 5, 8, 9, 10, 11, 14, 15, 16, 17, 18] c6_7_21 = true := rfl

private def c6_7_39 : Cert :=
  decode [21101720043588, 21101724237888, 21101518717108, 8508472351000639, 18937125404900, 10804087339616315, 21101736820788, 21101745209388, 21101749403688, 21101753597988,
  21151715950920, 21101518717108, 4013668816654371, 21100444909592, 21134536146964, 16822388916240, 17921900478476, 19031614619656, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_7_39 : checkCert 20 6 [(1, 8), (18, 11), (7, 0), (12, 19), (0, 6), (19, 13)] [2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 16, 17] [1, 2, 3, 4, 5, 7, 9, 10, 12, 14, 15, 16, 17, 18] c6_7_39 = true := rfl

private def c6_7_58 : Cert :=
  decode [21101720043588, 21101724237888, 21101518717108, 8508336791095359, 21101732626488, 21101736820788, 21101745209388, 21101749403688, 21186075558060, 19021412040872,
  10804097909264423, 21099908104224, 21100444909592, 21134536146964, 16822388916240, 17921900740620, 19021412040712, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_7_58 : checkCert 20 6 [(1, 9), (18, 10), (7, 0), (12, 19), (0, 6), (19, 13)] [2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 16, 17] [1, 2, 3, 4, 5, 7, 8, 11, 12, 14, 15, 16, 17, 18] c6_7_58 = true := rfl

private def c6_7_76 : Cert :=
  decode [21101720043588, 21186075885744, 9166531905718339, 21168895754488, 21186075885744, 8603581985853503, 21101732626488, 21101736820788, 21101745209388, 21168895754488,
  21186075885744, 10804095795335211, 21099639668772, 21099908104224, 21100444909592, 21134536146964, 16822389112848, 17921900478476, 19021412040712, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_7_76 : checkCert 20 6 [(1, 10), (18, 9), (7, 0), (12, 19), (0, 6), (19, 13)] [2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 16, 17] [1, 2, 3, 4, 5, 7, 8, 11, 12, 14, 15, 16, 17, 18] c6_7_76 = true := rfl

private def c6_7_96 : Cert :=
  decode [19031610425412, 21101724237888, 19021412368556, 19021412040872, 8603581985853503, 21101732626488, 21101736820788, 21151715950920, 21101518717108, 10804093681405999,
  21099371233320, 21099639668772, 21099908104224, 21100444909592, 21134536278036, 16822388916240, 17921900478476, 19021412040712, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_7_96 : checkCert 20 6 [(1, 11), (18, 8), (7, 0), (12, 19), (0, 6), (19, 13)] [2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 16, 17] [1, 2, 3, 4, 5, 7, 9, 10, 12, 14, 15, 16, 17, 18] c6_7_96 = true := rfl

private def c6_7_115 : Cert :=
  decode [21101720043588, 21101724237888, 16803871590460, 21101732626488, 21101736820788, 21099102797868, 21099371233320, 21099639668772, 21099908104224, 21100444975128,
  21134536146964, 16822388916240, 17921900478476, 19021412040712, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_7_115 : checkCert 20 6 [(1, 12), (18, 7), (7, 0), (12, 19), (0, 6), (19, 13)] [2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 16, 17] [1, 2, 3, 4, 5, 8, 9, 10, 11, 14, 15, 16, 17, 18] c6_7_115 = true := rfl

private def c6_7_130 : Cert :=
  decode [19006249566276, 17906737938496, 16803871066172, 15704359962680, 21098565926964, 21099102797868, 21099371233320, 21099639668772, 21099908104224, 21100444975128,
  21134536278036, 16822389112848, 17921900740620, 19021412368392, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_7_130 : checkCert 20 6 [(1, 14), (18, 5), (7, 0), (12, 19), (0, 6), (19, 13)] [2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 16, 17] [1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 15, 16, 17, 18] c6_7_130 = true := rfl

private def c6_7_145 : Cert :=
  decode [21101250937104, 9731196556675143, 17903382628416, 55238593675324, 20033686538296, 20016506734644, 19982147389484, 19964967520296, 19913964783652, 19913696348192,
  21100444909592, 21134536146964, 16822388916240, 17921900478476, 19021412040712, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_7_145 : checkCert 20 6 [(1, 15), (18, 4), (7, 0), (12, 19), (0, 6), (19, 13)] [2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 16, 17] [1, 2, 3, 5, 7, 8, 9, 10, 11, 12, 14, 16, 17, 18] c6_7_145 = true := rfl

private def c6_7_161 : Cert :=
  decode [21097358622788, 55295367907392, 20050866341948, 20033686997048, 20016506734644, 19982147389484, 19964967520296, 19913964783652, 19913696348192, 21100440780988,
  21186075820208, 24885894378950683, 21134536146964, 16822388916240, 17921900478476, 19021412040712, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_7_161 : checkCert 20 6 [(1, 16), (18, 3), (7, 0), (12, 19), (0, 6), (19, 13)] [2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 16, 17] [1, 2, 4, 5, 7, 8, 9, 10, 11, 12, 14, 15, 17, 18] c6_7_161 = true := rfl

private def c6_7_178 : Cert :=
  decode [21100444975588, 20088449204456, 56285890808000, 28211698172172291]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_7_178 : checkCert 20 6 [(1, 17), (18, 2), (7, 0), (12, 19), (0, 6), (19, 13)] [2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 16, 17] [1, 3, 4, 5, 7, 8, 9, 10, 11, 12, 14, 15, 16, 18] c6_7_178 = true := rfl

private def c6_7_182 : Cert :=
  decode [21097293676612, 20088579227712, 20088579227708, 20088579227704, 55315580125676, 10801814362392627, 20088579227692, 20130723594488, 10306999199729707, 20130455159112,
  10306999199729703, 21097354493984, 56285869836784, 21100440781288, 21101510328592, 28862561474582559, 21101450231828, 21186007400464, 19021343883276, 20097169162248, 2125825]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_7_182 : checkCert 20 6 [(1, 18), (18, 1), (7, 0), (12, 19), (0, 6), (19, 13)] [2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 16, 17] [2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17] c6_7_182 = true := rfl

private def c6_7 : Cert :=
  .C 1 (.cons 1 c6_7_1 (.cons 2 c6_7_2 (.cons 3 c6_7_5 (.cons 4 c6_7_8 (.cons 5 c6_7_12 (.cons 7 c6_7_21 (.cons 8 c6_7_39 (.cons 9 c6_7_58 (.cons 10 c6_7_76 (.cons 11 c6_7_96 (.cons
  12 c6_7_115 (.cons 14 c6_7_130 (.cons 15 c6_7_145 (.cons 16 c6_7_161 (.cons 17 c6_7_178 (.cons 18 c6_7_182 .nil))))))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_7 : checkCert 20 6 [(7, 0), (12, 19), (0, 6), (19, 13)] [1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18] [1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18] c6_7 = true := by
  apply checkedC (by rfl)
  exact (checkedCCons h6_7_1 (checkedCCons h6_7_2 (checkedCCons h6_7_5 (checkedCCons h6_7_8 (checkedCCons h6_7_12 (checkedCCons h6_7_21 (checkedCCons h6_7_39 (checkedCCons h6_7_58
  (checkedCCons h6_7_76 (checkedCCons h6_7_96 (checkedCCons h6_7_115 (checkedCCons h6_7_130 (checkedCCons h6_7_145 (checkedCCons h6_7_161 (checkedCCons h6_7_178 (checkedCCons
  h6_7_182 (by rfl)))))))))))))))))

private def c6_8 : Cert :=
  decode [56396446304744, 20068314448180, 21080174624960, 10206119007885387, 19999595364984, 16822120743236, 20054213198216, 28809580034132151, 28317320711510087, 19003162624068,
  20068314579008, 20051134775356, 20033954971704, 20016775495732, 19999595364400, 19965235757096, 19931144585252, 21082996670492, 19933774413848, 21134267711508, 16822120480784,
  17921632043020, 19021143605256, 1077314, 19003162624068, 17903651061824, 55238593675324, 20033954971704, 20016775168052, 19999595364400, 19021106249900, 10222200707614763,
  19021110444204, 10794219484481575, 21082996670492, 21117087907864, 21134267711508, 16822120480784, 17921632043020, 19021143605256, 1077310, 19006249566276, 17906737938496,
  16804139499580, 20033954971704, 20016775168052, 19999595364400, 21082191429672, 21082459865124, 21082996736028, 19933774413848, 21134267908116, 16822120742928, 17921632370700,
  19021143998472, 1077306, 19003162624068, 17903651061824, 16804139499580, 15704627937336, 14605116375092, 19999595364400, 21082191429672, 21082459865124, 21082996670492,
  21117087907864, 21134267908116, 16822120480784, 17921632043020, 19021143605256, 1077298, 19003162624068, 17903651061824, 16804139499580, 15704627937336, 14605116375092,
  13505604812848, 21082191429672, 21082459865124, 21082996670492, 21117087907864, 21134267711508, 16822120742928, 17921632043020, 19021143605256, 1077294, 19003162624068,
  17903651061824, 16804139499580, 15704627937336, 14605116375092, 13505604812848, 19021143998636, 10222200707614763, 21082459865124, 21082996670492, 21117087907864, 21134267711508,
  16822120480784, 17921632370700, 19021143605256, 1077290, 21084540239944, 56268975243332, 54018420965440, 54018420965436, 54018420965432, 54018420965424, 17921632370936,
  28809715324553263, 17921632370936, 22678976027691043, 56268711002140, 21185807515668, 21185807515664, 19021143998476, 19021143998472, 19021143998468, 2125861, 13336754717304,
  21082996671028, 17734800965944, 17921632043252, 28809030277272043, 15535777841624, 16822120481092, 17734801490228, 18834312528104, 28884485101598755, 21084540239940,
  21084544434240, 21084548630588, 21084552822840, 14436266606644, 21084561211440, 21084569600040, 21084573794340, 21082996738076, 21117088038936, 21134267908116, 16822120742928,
  17921632370700, 19021143998472, 1077278, 21202928667016, 16823970169156, 17923482059000, 21202920276200, 19022993293476, 28871497120491543, 18834314625092, 17734800965696,
  55307279597628, 20120601100344, 14436266278964, 13336754716720, 20120617879592, 20120622071844, 20120630394908, 20121163005976, 20121431375892, 55306071638032, 17906570297356,
  19006117445640, 1077266, 20054054011204, 28317207968614415, 53921174388960, 20120622072532, 20120647237888, 10301773534204107, 28316160232525835, 20120657264644, 1081345]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_8 : checkCert 20 6 [(8, 0), (11, 19), (0, 6), (19, 13)] [1, 2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 16, 17, 18] [1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18] c6_8 = true := rfl

private def c6_9 : Cert :=
  decode [19951010250824, 19999863800440, 20034223407576, 21133999538580, 17921364001012, 20088405164264, 20122395803892, 28321463207463091, 28317322858999879, 19003431059524,
  20068583014464, 20051403210812, 20034223407160, 20017043865652, 19999863799856, 19982684127276, 19950962606112, 21099639668764, 19950954217496, 21133999276052, 16821852045328,
  17921363607564, 19020875169800, 1077314, 19003431059524, 17903919497280, 55238593675324, 20034223407160, 20017043603508, 19999863799856, 19982684127276, 19950962606112,
  19950958411804, 21116819472408, 21133999276052, 16821852045328, 17921363607564, 19020875169800, 1077310, 19003431059524, 17903919497280, 16804407935036, 20034223407160,
  20017043603508, 19999863799856, 21064743190572, 21065548496928, 21099639799836, 21116819669016, 20051403604356, 21133995081920, 10214886546083863, 16821852373008, 17921364000780,
  19020875628552, 1077306, 19003431059524, 17903919497280, 16804407935036, 15704896372792, 14605384810548, 19999863799856, 21064743190572, 21065548496928, 21099639668764,
  21116819472408, 21133999276052, 16821852373008, 17921363607564, 19020875169800, 1077298, 19003431059528, 56251795439684, 19003431583808, 19003431583804, 19003431583800,
  55134843961392, 55135372443688, 56251531198500, 56251531198492, 21185539145748, 21185539145744, 19020875628556, 19020875628552, 19020875169796, 2125869, 21067360436296,
  56251795439684, 18851228680256, 18851228680252, 18851228680248, 45376946700336, 56251795439660, 45394386616352, 56251531198492, 21185539145748, 21185539145744, 19020875628556,
  19020875628552, 19020875628548, 2125865, 18851228155976, 56251795439684, 18851228680256, 18851228680252, 18851228680248, 45376946700336, 56251795439660, 45394386616352,
  56251531198492, 21185539145748, 21185539145744, 19020875628556, 54205247258632, 19020875169796, 2125861, 13353934586488, 21099639800372, 14453446148648, 56318371627416,
  18951891452136, 19538693390500, 8526064468889991, 17921364001012, 21067360436456, 28884485101598755, 21202651906116, 21202656100416, 16652469665852, 21202664489016, 14453446410292,
  21202672877616, 21202677071916, 21202689654816, 21203222200348, 21118933401624, 21136113205268, 16823965974544, 17923477536780, 19022989099016, 1077278, 21202660297096,
  17923477537012, 18851494494440, 19023024750760, 19006247469220, 28871497120491543, 20120332730840, 20121427181972, 17906566103284, 20120320147688, 28317343260090387,
  20071265140980, 18851492397288, 28317207968616463, 20071229620468, 18851494494440, 20088409882796, 28316039737513995, 20122634878980, 1081345]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_9 : checkCert 20 6 [(9, 0), (10, 19), (0, 6), (19, 13)] [1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17, 18] [1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18] c6_9 = true := rfl

private def c6_10 : Cert :=
  decode [19968190120008, 20000132235896, 20068851450168, 20037035426264, 27752949426948271, 20094621122724, 28238111850897479, 19003699494980, 20068851449920, 20051671646268,
  20034491842616, 20017312235572, 20000132235312, 19966041063468, 19968142409760, 19968138215452, 19968134021144, 21133730840596, 16821583609872, 17921095172108, 19020606734344,
  1077314, 19003699494980, 17904187932736, 55238593675324, 20034491842616, 20017312038964, 20000132235312, 19966041063468, 19968142409760, 21099371233308, 19968134021144,
  21133730840596, 16821583609872, 17921095172108, 19020606734344, 1077310, 19003699494980, 17904187932736, 16804676370492, 20034491842616, 20017312038964, 20000132235312,
  19966041063468, 19968142409760, 19968138215452, 19968134021144, 19968129826836, 19968125634576, 19968121438220, 19968117243912, 1077306, 19003699494980, 17904187932736,
  16804676370492, 15705164808248, 14605653246004, 20000132235312, 19966041063468, 19968142409760, 21099371233308, 21116551036952, 21133730840596, 16821583609872, 19968121438220,
  19020606734344, 1077298, 18868408483912, 18868408483908, 18868408483904, 18868408483900, 18868408483896, 46493369696304, 46493898178600, 56234351394852, 56234351394844,
  21185270775828, 21185270775824, 19020607258636, 46493898178568, 19020607258628, 2125869, 18868408025160, 18868408483908, 18868408483904, 18868408483900, 18868408483896,
  46476458262576, 56234615636012, 46493898178592, 56234351394844, 21185270775828, 21185270775824, 19020607258636, 46493898178568, 19020606734340, 2125865, 18868408483912,
  18868408483908, 18868408483904, 18868408483900, 18868408483896, 46476458262576, 56234615636012, 46493898178592, 56234351394844, 21185270775828, 21185270775824, 19020607258636,
  46493898178568, 11309463175172, 2125861, 13371114455672, 21101749404212, 21118929207780, 18934980018408, 25986309084416471, 18868672266472, 19538687099044, 10830484074402123,
  17769161097528, 18868672266472, 19022984904868, 28884485101600803, 18868672725060, 21202387730496, 16669649469500, 15570137841720, 14470626213940, 13371114586160, 11189271199788,
  11323757363232, 21203218006044, 21118929207320, 21136109010964, 16823961780240, 17923473342476, 19022984904712, 1077278, 16823961780548, 17769161097528, 18868674363624,
  56386818539748, 19022984904868, 28871497120491543, 15570137579992, 20121423315348, 17769160704312, 19006113251492, 28317343260090387, 17769161097528, 19006073471140,
  28317207968616463, 15570137842136, 20121422987668, 17769161097528, 20122674790712, 10302942603118771, 20088440815780, 28317322858997771, 20122630684676, 1081345]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_10 : checkCert 20 6 [(10, 0), (9, 19), (0, 6), (19, 13)] [1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17, 18] [1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18] c6_10 = true := rfl

private def c6_11 : Cert :=
  decode [19985369989192, 20034760278488, 20086300082400, 20054078980488, 55238585287040, 28321397709213899, 20097039138980, 28246890999980103, 19003967930436, 20069119885376,
  20051940081724, 20034760278072, 20017580605492, 19983489237040, 19982952431656, 19982683996196, 21099102797852, 19985313824792, 21133462405140, 16821315174416, 17920826736652,
  19020338298888, 1077314, 19003967930436, 17904456368192, 55238425903164, 20034760278072, 20017580474420, 19983489237040, 19982952431656, 19982683996196, 21099102797852,
  21116282601496, 19985309630484, 55315735314448, 17920826736652, 19020338298888, 1077310, 19003967930436, 17906737938496, 16804944805948, 20034760278072, 20017580474420,
  19983489237040, 19982952431656, 19982683996196, 19985318019100, 19985313824792, 19985309630484, 19985305438224, 19985301241868, 19985297047560, 1077306, 18885588287556,
  17786076659776, 16686565031996, 15587053404216, 14487541776436, 12305698392112, 12406630121512, 12406361686052, 21099102797852, 21116282601496, 21133462405140, 16821315174416,
  17920826736652, 12408974737416, 1077298, 18885587894340, 17786076332096, 16686564769852, 15587053207608, 14487541645364, 12305698324528, 12406630121512, 12406361686052,
  21099102797852, 21116282601496, 21133462405140, 16821315174416, 17920826736652, 19020338298888, 1077294, 18885588287560, 18885588287556, 18885588287552, 18885588287548,
  18885588287544, 47575969824816, 17786076660020, 28783327146149935, 17786076660020, 24367825787291683, 56369374494748, 56369374494740, 56369374494736, 54204710977548,
  47593409740808, 12408974737412, 2125865, 18885587894340, 17786076659776, 16686564769852, 15587053207608, 14487541645364, 12305698324528, 12271338651688, 19022981169324,
  10855770660800551, 21101745209372, 21118925013016, 21136104816660, 16823957585936, 17923469148172, 19022980710408, 1077286, 12305962566264, 21101745209908, 17786340573496,
  21230098907380, 24323847469666855, 21136104817044, 16686829273480, 17923469672696, 18885852135656, 28884485101598755, 18885852528708, 17786340900928, 16685222593060,
  21203482509800, 56388643129604, 26558058184316991, 15587317645368, 14487806017588, 12305962631216, 12271602892840, 12254423023652, 21203213811740, 21118925013016, 21136104816660,
  16823957585936, 17923469148172, 19022980710408, 1077278, 16686829273480, 16823957588292, 17818557219368, 9106606541244727, 18885852528872, 12425886171300, 28871497120491543,
  18885854232644, 17786340573248, 16686829011004, 15587317448760, 14487805886516, 12305962565680, 20122272071852, 6283060714670123, 20122272071852, 10301616800401447, 20120882053148,
  20121150423064, 20121418792980, 55306107289616, 17906557714444, 19006117445640, 1077266, 16686829011336, 28317207968614415, 16686829273480, 16686829273480, 28317001810184375,
  28317320711507979, 20122626490372, 1081345]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_11 : checkCert 20 6 [(11, 0), (8, 19), (0, 6), (19, 13)] [1, 2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 16, 17, 18] [1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18] c6_11 = true := rfl

private def c6_12 : Cert :=
  decode [20921084674240, 20002147205288, 10241372099448907, 20035028845016, 20097039138980, 28255704036937799, 19004236693572, 55186785765440, 20052208713788, 20035028844600,
  20000937541684, 20000400670764, 20000132235304, 19999863799844, 20002502017056, 20002493628440, 20002489434132, 16821046738960, 17920558301196, 19020069863432, 1077314,
  19004236693572, 17904725065792, 55238593675324, 20035028844600, 20000937541684, 20000400670764, 20000132235304, 19999863799844, 20002502017056, 21116014166040, 21133193969684,
  20131384197408, 26626762629711891, 17920558301196, 19020069863432, 1077310, 19006249566276, 17904725065792, 16805213438012, 15705701812280, 20000937541684, 20000400670764,
  20000132235304, 19999863799844, 20002502017056, 20002493628440, 20002489434132, 55186843174928, 20002481045516, 20002476851208, 1077306, 18902768091204, 17803256463424,
  16703744835644, 15604233207864, 13422389821492, 13506410119212, 13506141683752, 13505873248292, 13508511465504, 21116014166040, 21133193969684, 16821046738960, 17920558301196,
  19020069863432, 1077298, 19031610425412, 17803256463424, 16703744835644, 15604233207864, 13422389821492, 16703744639364, 13508549214388, 10758760336199727, 13506141683752,
  13505873248292, 13508511465504, 13508503076888, 13508498882580, 16823684956340, 8612376199825427, 13508490493964, 19021902774684, 27752673205815307, 1077294, 18902768093252,
  17803256463424, 16703744835644, 15604233207864, 13422389821492, 13388030083116, 17803256201524, 21187640557744, 10855360524980267, 13505873248292, 13508511465504, 21118920818712,
  21136100622356, 16823953391632, 17923464953868, 19022976516104, 1077290, 18902768091204, 21187623911600, 9115267310291011, 16703744835644, 15604233207864, 13422389821492,
  13388030083116, 13370850213928, 18903032004836, 19022976975020, 10855768513318951, 13508511465504, 21118920818712, 21136100622356, 16823953391632, 17923464953868, 19022976516104,
  1077286, 18902765666372, 17803520704576, 21754489667764, 8552452648339519, 15604497449016, 13422654062644, 13388294324268, 13371114455080, 13353934585892, 16704008880516,
  13525460648116, 6828418415988771, 21118920818712, 21136100622356, 16823953391632, 17923464953868, 19031614619656, 1077282, 18903032332356, 17803520704576, 16704009076796,
  15604497383972, 15603427901824, 21153272561996, 56354832318712, 15688521941212, 26003901137299515, 13422654062644, 13388294324268, 13371114455080, 13353934585892, 13522780487712,
  21118920818712, 21136100622356, 16823953391632, 17923464953868, 19022976516104, 1077278, 15604497449432, 16704009077128, 18952694661352, 19005714792612, 8552452647293319,
  16823953391940, 17803520704824, 19022976516260, 28871497120493591, 15602886705700, 20121138233832, 20121943539984, 28315602088106459, 20121414599060, 17803482694356,
  17836001133016, 55307262820756, 19006109057188, 9115402466500919, 28317343260088339, 15604497449432, 18901423489576, 27692751969585383, 28317207968616463, 18903032332520,
  20119577954496, 28315602020995083, 20122674724868, 1081345]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_12 : checkCert 20 6 [(12, 0), (7, 19), (0, 6), (19, 13)] [1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18] [1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18] c6_12 = true := rfl

private def c6_13 : Cert :=
  decode [20019729727560, 18970145063220, 18918723162360, 20086838591636, 18920213971032, 27700999380541819, 18919410762032, 18920212136036, 27987394277935359, 20086838591636,
  19004504801420, 18920211873888, 18920213971032, 27701550210103367, 17820436070520, 9738106487965871, 27138243911747651, 16721155326740, 16721159389892, 21230501560432,
  26575645068761267, 16720924639368, 16721188880484, 16721188880472, 26574885937487935, 21230633681008, 28860817013213367, 20018385715348, 20018385715340, 14539345428576,
  14539345494104, 25457779977234491, 20017848909892, 20017848909888, 20017848909884, 14606190116920, 14606190182448, 14504721514540, 14504721514536, 14504721514532, 14504985755680,
  14504985755676, 14504985755668, 14504985821200, 14504985755660, 14504985755656, 1077297, 14537202205140, 20122934771800, 25432152975872195, 20017580474512, 14605921681536,
  14487541645432, 14487805886572, 20119271833688, 25730176534982703, 20017312038980, 20017312038976, 20017312038972, 14605653246008, 14605653246000, 14605653245996, 17820398321972,
  56372064551084, 7478094562594859, 14470361776164, 14470626017312, 14470626017308, 14470626017300, 20120068753424, 20120068751372, 14470626017288, 1077289, 20017043603524,
  20017043603520, 20017043603516, 14605384810552, 14605384810544, 14605384810540, 14605384810536, 17818020348212, 56372064551084, 10855766365835303, 14453446148128, 14453446148124,
  14453446148116, 20120337186832, 20120337188876, 14453446148104, 1077285, 20019681820740, 20019681820736, 20019681820732, 14608023027768, 14608023027760, 14608023027756,
  14608023027752, 14608023027748, 21230637875232, 14622292049948, 21202937380884, 20120605622288, 14622292049932, 20120605624328, 1077281, 20019677626436, 20019677626432,
  20019677626428, 14608018833464, 14608018833456, 14608018833452, 14608018833448, 14608018833444, 14624930267168, 21101737216028, 14622023614484, 20120873664528, 14622023614476,
  14622023614472, 1077277, 21230637875312, 7452913068673415, 21135291646280, 21230637875312, 9124170742892855, 17922387673336, 56317293953252, 19021899301032, 20019669237908,
  20121410404448, 20121410404440, 25955497128511511, 20019665045572, 20019665043736, 26626640222095427, 16820778303548, 16820778893368, 16820778893360, 16823949197356,
  16823949197352, 16823949197348, 16823949197344, 16823949787164, 16823949197332, 20122938966032, 20054033039372, 20121735200776, 1077265, 17889413497004, 20018654216332,
  17923460759676, 27420116105828743, 17923504734316, 27191072979421363, 17920290521236, 17920290521820, 28264487413876879, 17920290521224, 17923460759652, 17906549325920,
  27189630209112079, 18971701870840, 19019801428112, 14624909295724, 19006060888156, 27752512515743755, 20122674724868, 1081346]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_13 : checkCert 20 6 [(13, 0), (6, 19), (0, 6), (19, 13)] [1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18] [1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18] c6_13 = true := rfl

private def c7_7_1 : Cert :=
  decode [20120929894400]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_7_1 : checkCert 20 7 [(1, 1), (18, 18), (7, 0), (12, 19), (0, 7), (19, 12)] [2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 16, 17] [2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 16, 17] c7_7_1 = true := rfl

private def c7_7_2 : Cert :=
  decode [55305297788928]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_7_2 : checkCert 20 7 [(1, 2), (18, 17), (7, 0), (12, 19), (0, 7), (19, 12)] [2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 16, 17] [1, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 16, 18] c7_7_2 = true := rfl

private def c7_7_3 : Cert :=
  decode [20122934771940, 10301885403630043, 20036878401940, 20120929894564, 28290872370006267, 19020069863656, 28317207968620547]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_7_3 : checkCert 20 7 [(1, 3), (18, 16), (7, 0), (12, 19), (0, 7), (19, 12)] [2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 16, 17] [1, 2, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 17, 18] c7_7_3 = true := rfl

private def c7_7_10 : Cert :=
  decode [55298712731952, 20071135117564, 28255635317461387, 55306076029256, 19020069863656, 55281277010088, 28317207968620547]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_7_10 : checkCert 20 7 [(1, 4), (18, 15), (7, 0), (12, 19), (0, 7), (19, 12)] [2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 16, 17] [1, 2, 3, 5, 6, 8, 9, 10, 11, 13, 14, 16, 17, 18] c7_7_10 = true := rfl

private def c7_7_17 : Cert :=
  decode [18971757773108, 6916378273515591, 20002481047616, 55305239986884, 55305239986824, 55305279832476, 20129515634996, 18954309468384, 20120920326336, 10301883289710655,
  20130853617892, 10301885403629627, 20002493630516, 56388439048520, 21204603830448, 10301891745419311, 20002506213416, 20002510407716, 20120894701600, 20120902959128,
  20036878401556, 16807062929424, 17906574491660, 19006086053896, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_7_17 : checkCert 20 7 [(1, 5), (18, 14), (7, 0), (12, 19), (0, 7), (19, 12)] [2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 16, 17] [1, 2, 3, 4, 6, 8, 9, 10, 11, 13, 15, 16, 17, 18] c7_7_17 = true := rfl

private def c7_7_42 : Cert :=
  decode [12423000490696, 14622023615016, 17920558301496, 17923517251828, 24939425772343787, 15721535177176, 15604497451412, 16821046739336, 56337673486664, 16704009079108,
  17920558301496, 48658565761276, 17922680619336, 9176840832813303, 19020076155112, 48675745632432, 28871497120507907]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_7_42 : checkCert 20 7 [(1, 6), (18, 13), (7, 0), (12, 19), (0, 7), (19, 12)] [2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 16, 17] [1, 2, 3, 4, 5, 8, 9, 10, 11, 14, 15, 16, 17, 18] c7_7_42 = true := rfl

private def c7_7_59 : Cert :=
  decode [19020076154948, 13525401929792, 19021412892848, 8508472351000639, 21230633681124, 10804087339616315, 13525414512692, 13525422901292, 13525427095592, 13525431289892,
  21101757857824, 21100444909592, 15722877354004, 16822388916240, 17921900478476, 19021418332168, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_7_59 : checkCert 20 7 [(1, 8), (18, 11), (7, 0), (12, 19), (0, 7), (19, 12)] [2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 16, 17] [1, 2, 3, 4, 5, 6, 9, 10, 13, 14, 15, 16, 17, 18] c7_7_59 = true := rfl

private def c7_7_76 : Cert :=
  decode [19022976516164, 17923464953920, 16823953391676, 15724441829432, 14624930267188, 12425907142700, 19538823413928, 10786499280767019, 19538823413928, 10804097909262375,
  21099908169760, 21100444909592, 15722877354004, 16822388916240, 19538812928168, 9115402601760783, 19021412040712, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_7_76 : checkCert 20 7 [(1, 9), (18, 10), (7, 0), (12, 19), (0, 7), (19, 12)] [2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 16, 17] [1, 2, 3, 4, 5, 6, 8, 11, 13, 14, 15, 16, 17, 18] c7_7_76 = true := rfl

private def c7_7_94 : Cert :=
  decode [19006065082436, 17906553520192, 16807041957948, 15707530395704, 14608018833460, 12408995708972, 19581370433704, 10301614652917803, 19581370433704, 10803015577503783,
  21099908169760, 21100444909592, 15722877354004, 19581489971368, 4101599682103315, 17921900478476, 19021412040712, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_7_94 : checkCert 20 7 [(1, 10), (18, 9), (7, 0), (12, 19), (0, 7), (19, 12)] [2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 16, 17] [1, 2, 3, 4, 5, 6, 8, 11, 13, 14, 15, 16, 17, 18] c7_7_94 = true := rfl

private def c7_7_112 : Cert :=
  decode [19006065082436, 17906553520192, 16807041957948, 15707530395704, 14608018833460, 19985318019116, 19964967520296, 19913964783652, 21099908169760, 21100444909592,
  21135316222280, 21186618720432, 7989502694920215, 16822388916240, 17921900478476, 19021412040712, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_7_112 : checkCert 20 7 [(1, 11), (18, 8), (7, 0), (12, 19), (0, 7), (19, 12)] [2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 16, 17] [1, 2, 3, 4, 5, 6, 9, 10, 13, 14, 15, 16, 17, 18] c7_7_112 = true := rfl

private def c7_7_129 : Cert :=
  decode [19006065082436, 17906553520192, 16807041957948, 15707530395704, 20019677626420, 19985318019116, 19964967520296, 19913964783652, 21099908169760, 21100444909592,
  15722877354004, 16822388916240, 17921900478476, 20122932674568, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_7_129 : checkCert 20 7 [(1, 13), (18, 6), (7, 0), (12, 19), (0, 7), (19, 12)] [2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 16, 17] [1, 2, 3, 4, 5, 8, 9, 10, 11, 14, 15, 16, 17, 18] c7_7_129 = true := rfl

private def c7_7_144 : Cert :=
  decode [19006065082436, 17906553520192, 16807041957948, 20036857430072, 20019677626420, 19985318019116, 19964967520296, 19913964783652, 19006247469284, 6924075927603235,
  19916594612248, 19006247469284, 7989502694918167, 19916586223632, 19031744643300, 9115402601760783, 19021418332168, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_7_144 : checkCert 20 7 [(1, 14), (18, 5), (7, 0), (12, 19), (0, 7), (19, 12)] [2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 16, 17] [1, 2, 3, 4, 6, 8, 9, 10, 11, 13, 15, 16, 17, 18] c7_7_144 = true := rfl

private def c7_7_162 : Cert :=
  decode [19006065082436, 17906553520192, 20054037233724, 20036857430072, 20019677626420, 19982147389484, 19964967520296, 19913964783652, 21151715950920, 10301204550649891,
  19916594612248, 15722847994504, 20071209369908, 50788861151492, 20088389239008, 20122212106444, 15722873159872, 7989502694928407, 16821852242648, 16823731290308, 28315174772412435,
  19916582029324, 19021418332168, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_7_162 : checkCert 20 7 [(1, 15), (18, 4), (7, 0), (12, 19), (0, 7), (19, 12)] [2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 16, 17] [1, 2, 3, 5, 6, 8, 9, 10, 11, 13, 14, 16, 17, 18] c7_7_162 = true := rfl

private def c7_7_186 : Cert :=
  decode [19006065082436, 20071217037376, 20054037233724, 20036857430072, 20016507127860, 19985318019116, 19964967520296, 19913964783652, 21099908169760, 19916594612248,
  15722877354004, 16822388916240, 17921900478476, 19021412040712, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_7_186 : checkCert 20 7 [(1, 16), (18, 3), (7, 0), (12, 19), (0, 7), (19, 12)] [2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 16, 17] [1, 2, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 17, 18] c7_7_186 = true := rfl

private def c7_7_201 : Cert :=
  decode [20085223784672, 10820847509965207, 28211698172168195]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_7_201 : checkCert 20 7 [(1, 17), (18, 2), (7, 0), (12, 19), (0, 7), (19, 12)] [2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 16, 17] [1, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 16, 18] c7_7_201 = true := rfl

private def c7_7_204 : Cert :=
  decode [20119587717120]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_7_204 : checkCert 20 7 [(1, 18), (18, 1), (7, 0), (12, 19), (0, 7), (19, 12)] [2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 16, 17] [2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 16, 17] c7_7_204 = true := rfl

private def c7_7 : Cert :=
  .C 1 (.cons 1 c7_7_1 (.cons 2 c7_7_2 (.cons 3 c7_7_3 (.cons 4 c7_7_10 (.cons 5 c7_7_17 (.cons 6 c7_7_42 (.cons 8 c7_7_59 (.cons 9 c7_7_76 (.cons 10 c7_7_94 (.cons 11 c7_7_112
  (.cons 13 c7_7_129 (.cons 14 c7_7_144 (.cons 15 c7_7_162 (.cons 16 c7_7_186 (.cons 17 c7_7_201 (.cons 18 c7_7_204 .nil))))))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_7 : checkCert 20 7 [(7, 0), (12, 19), (0, 7), (19, 12)] [1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18] [1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18] c7_7 = true := by
  apply checkedC (by rfl)
  exact (checkedCCons h7_7_1 (checkedCCons h7_7_2 (checkedCCons h7_7_3 (checkedCCons h7_7_10 (checkedCCons h7_7_17 (checkedCCons h7_7_42 (checkedCCons h7_7_59 (checkedCCons h7_7_76
  (checkedCCons h7_7_94 (checkedCCons h7_7_112 (checkedCCons h7_7_129 (checkedCCons h7_7_144 (checkedCCons h7_7_162 (checkedCCons h7_7_186 (checkedCCons h7_7_201 (checkedCCons
  h7_7_204 (by rfl)))))))))))))))))

private def c7_8_1 : Cert :=
  decode [20122674724864]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_8_1 : checkCert 20 7 [(1, 1), (18, 18), (8, 0), (11, 19), (0, 7), (19, 12)] [2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 16, 17] [2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 16, 17] c7_8_1 = true := rfl

private def c7_8_2 : Cert :=
  decode [19021149897172, 9738828748163215, 19021143998580, 27683941047603203]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_8_2 : checkCert 20 7 [(2, 1), (17, 18), (8, 0), (11, 19), (0, 7), (19, 12)] [1, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 16, 18] [2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 16, 17] c7_8_2 = true := rfl

private def c7_8_6 : Cert :=
  decode [53073762517168, 17921632370836, 19933751675020, 17921632043124, 17906570297440, 27120647497852931]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_8_6 : checkCert 20 7 [(3, 1), (16, 18), (8, 0), (11, 19), (0, 7), (19, 12)] [1, 2, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 17, 18] [2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 16, 17] c7_8_6 = true := rfl

private def c7_8_12 : Cert :=
  decode [16822120742980, 16822120480832, 16822112354576, 26627303795591231, 16822120742968, 16822120480820, 16822120742956, 16822120480808, 16822120480804, 16822120480800,
  16823970168856, 16807058735124, 20054054010896, 20054054010892, 20054089465864, 1077249]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_8_12 : checkCert 20 7 [(4, 1), (15, 18), (8, 0), (11, 19), (0, 7), (19, 12)] [1, 2, 3, 5, 6, 7, 9, 10, 12, 13, 14, 16, 17, 18] [2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 16, 17] c7_8_12 = true := rfl

private def c7_8_28 : Cert :=
  decode [15722609115204, 15722608918592, 15722604921028, 8049975767337023, 15722609115192, 15722608918580, 15722608918572, 15722608918568, 15722608918564, 15722608918560,
  15724458606616, 20036874207252, 20036874207248, 20036874207244, 20120661458952, 1077249]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_8_28 : checkCert 20 7 [(5, 1), (14, 18), (8, 0), (11, 19), (0, 7), (19, 12)] [1, 2, 3, 4, 6, 7, 9, 10, 12, 13, 15, 16, 17, 18] [2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 16, 17] c7_8_28 = true := rfl

private def c7_8_44 : Cert :=
  decode [21117088038980, 21117088038976, 21117033513428, 21117083844804, 10811949009866815, 19933774413880, 21117088038964, 21117087907884, 21117087907880, 21117087907876,
  21117087907872, 21203494764568, 20121163005972, 20121163005968, 20121163137036, 20121163005960, 1077249]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_8_44 : checkCert 20 7 [(6, 1), (13, 18), (8, 0), (11, 19), (0, 7), (19, 12)] [1, 2, 3, 4, 5, 7, 9, 10, 12, 14, 15, 16, 17, 18] [2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 16, 17] c7_8_44 = true := rfl

private def c7_8_61 : Cert :=
  decode [21082996736068, 21082996670528, 20033905033684, 21083776876876, 21082992541892, 28321581319067711, 21082996736056, 21082996670516, 21082996670508, 21082996670504,
  21082996670500, 21082996670496, 21202962153496, 20120630394900, 20120630394896, 20120630394892, 20120661458952, 1077249]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_8_61 : checkCert 20 7 [(7, 1), (12, 18), (8, 0), (11, 19), (0, 7), (19, 12)] [1, 2, 3, 4, 5, 6, 9, 10, 13, 14, 15, 16, 17, 18] [2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 16, 17] c7_8_61 = true := rfl

private def c7_8_79 : Cert :=
  decode [21080145264708, 21082459865152, 17921598816504, 10206098909825087, 21082459865144, 21082459865140, 21082459865132, 21082459865128, 19538823413928, 10795301816240167,
  21084573794336, 21202953830424, 20120622071828, 20120622071824, 20120622071820, 20120393023496, 1077249]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_8_79 : checkCert 20 7 [(9, 1), (10, 18), (8, 0), (11, 19), (0, 7), (19, 12)] [1, 2, 3, 4, 5, 6, 7, 12, 13, 14, 15, 16, 17, 18] [2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 16, 17] c7_8_79 = true := rfl

private def c7_8_96 : Cert :=
  decode [21082191429700, 21082191429696, 20097169162408, 10301616800401471, 21082191429688, 21082191429684, 21082191429676, 19023028945064, 10301616800401451, 21084569600036,
  21084569600032, 21202949636120, 20120617877524, 20120617877520, 8973068206092, 20120661458952, 1077249]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_8_96 : checkCert 20 7 [(10, 1), (9, 18), (8, 0), (11, 19), (0, 7), (19, 12)] [1, 2, 3, 4, 5, 6, 7, 12, 13, 14, 15, 16, 17, 18] [2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 16, 17] c7_8_96 = true := rfl

private def c7_8_113 : Cert :=
  decode [20002502017092, 20002502017088, 20002502017084, 20002502017080, 20002502017076, 13508511465516, 13508511465512, 21084561211428, 13522780487712, 13522780487704,
  13336754978836, 20120609488912, 13522780487692, 20120661458952, 1077249]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_8_113 : checkCert 20 7 [(12, 1), (7, 18), (8, 0), (11, 19), (0, 7), (19, 12)] [1, 2, 3, 4, 5, 6, 9, 10, 13, 14, 15, 16, 17, 18] [2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 16, 17] c7_8_113 = true := rfl

private def c7_8_128 : Cert :=
  decode [20019681820740, 21081386123328, 20019681820732, 20019681820728, 20019681820724, 14608023027756, 14608023027752, 21084557017124, 14622292049952, 14622292049944,
  20120605294612, 20120605294608, 20120605294604, 20120661458952, 1077249]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_8_128 : checkCert 20 7 [(13, 1), (6, 18), (8, 0), (11, 19), (0, 7), (19, 12)] [1, 2, 3, 4, 5, 7, 9, 10, 12, 14, 15, 16, 17, 18] [2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 16, 17] c7_8_128 = true := rfl

private def c7_8_143 : Cert :=
  decode [20036861624388, 20036861624384, 20036861624380, 20036861624376, 15707534590004, 15707534589996, 15707534589992, 21084552822820, 15721803612192, 15721803612184,
  20120601100308, 20120601100304, 15721803612172, 20120661458952, 1077249]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_8_143 : checkCert 20 7 [(14, 1), (5, 18), (8, 0), (11, 19), (0, 7), (19, 12)] [1, 2, 3, 4, 6, 7, 9, 10, 12, 13, 15, 16, 17, 18] [2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 16, 17] c7_8_143 = true := rfl

private def c7_8_158 : Cert :=
  decode [20051134777412, 20054041428032, 20054041428028, 16807046152248, 16807046152244, 16807046152236, 16807046152232, 17921632370936, 19021143998640, 8517268175589415,
  16821315174432, 16821315174424, 20120596908052, 20120596908048, 16821315174412, 20120596908040, 1077249]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_8_158 : checkCert 20 7 [(15, 1), (4, 18), (8, 0), (11, 19), (0, 7), (19, 12)] [1, 2, 3, 5, 6, 7, 9, 10, 12, 13, 14, 16, 17, 18] [2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 16, 17] c7_8_158 = true := rfl

private def c7_8_175 : Cert :=
  decode [20071221231684, 20071221231680, 17906557714492, 17906557714488, 17906557714484, 17906557714476, 17906557714472, 17734801489956, 17920826736672, 21202924470296,
  20120592711700, 53107885277200, 17920826736652, 20120592711688, 1077249]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_8_175 : checkCert 20 7 [(16, 1), (3, 18), (8, 0), (11, 19), (0, 7), (19, 12)] [1, 2, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 17, 18] [2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 16, 17] c7_8_175 = true := rfl

private def c7_8_190 : Cert :=
  decode [19006247469192, 28808996219521515, 20114342740064, 9713515283614007, 20120588517472, 27752814939740163]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_8_190 : checkCert 20 7 [(17, 1), (2, 18), (8, 0), (11, 19), (0, 7), (19, 12)] [1, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 16, 18] [2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 16, 17] c7_8_190 = true := rfl

private def c7_8_196 : Cert :=
  decode [20119856152576]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_8_196 : checkCert 20 7 [(18, 1), (1, 18), (8, 0), (11, 19), (0, 7), (19, 12)] [2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 16, 17] [2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 16, 17] c7_8_196 = true := rfl

private def c7_8 : Cert :=
  .V 1 (.cons 1 c7_8_1 (.cons 2 c7_8_2 (.cons 3 c7_8_6 (.cons 4 c7_8_12 (.cons 5 c7_8_28 (.cons 6 c7_8_44 (.cons 7 c7_8_61 (.cons 9 c7_8_79 (.cons 10 c7_8_96 (.cons 12 c7_8_113
  (.cons 13 c7_8_128 (.cons 14 c7_8_143 (.cons 15 c7_8_158 (.cons 16 c7_8_175 (.cons 17 c7_8_190 (.cons 18 c7_8_196 .nil))))))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_8 : checkCert 20 7 [(8, 0), (11, 19), (0, 7), (19, 12)] [1, 2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 16, 17, 18] [1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18] c7_8 = true := by
  apply checkedV (by rfl)
  exact (checkedVCons h7_8_1 (checkedVCons h7_8_2 (checkedVCons h7_8_6 (checkedVCons h7_8_12 (checkedVCons h7_8_28 (checkedVCons h7_8_44 (checkedVCons h7_8_61 (checkedVCons h7_8_79
  (checkedVCons h7_8_96 (checkedVCons h7_8_113 (checkedVCons h7_8_128 (checkedVCons h7_8_143 (checkedVCons h7_8_158 (checkedVCons h7_8_175 (checkedVCons h7_8_190 (checkedVCons
  h7_8_196 (by rfl)))))))))))))))))

private def c7_9_1 : Cert :=
  decode [20120393023488]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_9_1 : checkCert 20 7 [(1, 1), (18, 18), (9, 0), (10, 19), (0, 7), (19, 12)] [2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17] [2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 16, 17] c7_9_1 = true := rfl

private def c7_9_2 : Cert :=
  decode [20036870275476, 20120328538504, 28316039737511939]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_9_2 : checkCert 20 7 [(1, 2), (18, 17), (9, 0), (10, 19), (0, 7), (19, 12)] [2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17] [1, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 16, 18] c7_9_2 = true := rfl

private def c7_9_5 : Cert :=
  decode [20120332730840, 20036870013332, 20120328538504, 28317207968618499]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_9_5 : checkCert 20 7 [(1, 3), (18, 16), (9, 0), (10, 19), (0, 7), (19, 12)] [2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17] [1, 2, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 17, 18] c7_9_5 = true := rfl

private def c7_9_9 : Cert :=
  decode [20036870013332, 16652469272968, 18851492397288, 19006113317032, 19005983228068, 28317207968622595]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_9_9 : checkCert 20 7 [(1, 4), (18, 15), (9, 0), (10, 19), (0, 7), (19, 12)] [2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17] [1, 2, 3, 5, 6, 8, 9, 10, 11, 13, 14, 16, 17, 18] c7_9_9 = true := rfl

private def c7_9_15 : Cert :=
  decode [20120320147524, 20120324341824, 20120328538172, 20120332730424, 20120336924724, 13353934782512, 20120345313324, 20120357830688, 20120890441756, 20121158811672,
  20036870012948, 16807054540816, 17923517251596, 19006077665288, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_9_15 : checkCert 20 7 [(1, 5), (18, 14), (9, 0), (10, 19), (0, 7), (19, 12)] [2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17] [1, 2, 3, 4, 6, 8, 9, 10, 11, 13, 15, 16, 17, 18] c7_9_15 = true := rfl

private def c7_9_30 : Cert :=
  decode [18851492397124, 17751980834880, 21202660296764, 15552957710392, 14453446148148, 13353934585904, 12254423023660, 21202689589280, 21203222200348, 21203490570264,
  15724454412308, 16823965974544, 17923477536780, 19023028879368, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_9_30 : checkCert 20 7 [(1, 6), (18, 13), (9, 0), (10, 19), (0, 7), (19, 12)] [2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17] [1, 2, 3, 4, 5, 8, 9, 10, 11, 14, 15, 16, 17, 18] c7_9_30 = true := rfl

private def c7_9_45 : Cert :=
  decode [21067360436292, 17751980834880, 16652469272636, 15552957710392, 14453446148148, 13353934585904, 12254423023660, 21065548498976, 21099639799836, 21116819669016,
  15722340745236, 16821852373008, 17921364000780, 19020875628552, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_9_45 : checkCert 20 7 [(1, 8), (18, 11), (9, 0), (10, 19), (0, 7), (19, 12)] [2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17] [1, 2, 3, 4, 5, 6, 9, 10, 13, 14, 15, 16, 17, 18] c7_9_45 = true := rfl

private def c7_9_60 : Cert :=
  decode [18851492397124, 17751980834880, 16652469272636, 15552957710392, 14453446148148, 13353934585904, 12254423023660, 21065548431392, 21099639668764, 21116819472408,
  15722340483092, 16821852045328, 17921363607564, 19020875169800, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_9_60 : checkCert 20 7 [(1, 9), (18, 10), (9, 0), (10, 19), (0, 7), (19, 12)] [2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17] [1, 2, 3, 4, 5, 6, 8, 11, 13, 14, 15, 16, 17, 18] c7_9_60 = true := rfl

private def c7_9_75 : Cert :=
  decode [18851228680260, 21067364630592, 19020875628716, 8525928977139775, 21067373019192, 21067377213492, 21067381407792, 21067385602092, 21065548431392, 21099639668764,
  21116819472408, 15722340483092, 16821852045328, 17921363607564, 19020875628552, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_9_75 : checkCert 20 7 [(1, 10), (18, 9), (9, 0), (10, 19), (0, 7), (19, 12)] [2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17] [1, 2, 3, 4, 5, 6, 8, 11, 13, 14, 15, 16, 17, 18] c7_9_75 = true := rfl

private def c7_9_91 : Cert :=
  decode [19003431059524, 17903919497280, 16804407935036, 15704896372792, 14605384810548, 13505873248304, 19982683996204, 21065548431392, 21099639668764, 21116819472408,
  15722340483092, 16821852045328, 17921364000780, 19020875169800, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_9_91 : checkCert 20 7 [(1, 11), (18, 8), (9, 0), (10, 19), (0, 7), (19, 12)] [2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17] [1, 2, 3, 4, 5, 6, 9, 10, 13, 14, 15, 16, 17, 18] c7_9_91 = true := rfl

private def c7_9_106 : Cert :=
  decode [19003431059524, 17903919497280, 16804407935036, 15704896372792, 20017043603508, 19999863799856, 19982683996204, 21065548431392, 21099639668764, 21116819472408,
  15722340745236, 16821852045328, 17921363607564, 19020875169800, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_9_106 : checkCert 20 7 [(1, 13), (18, 6), (9, 0), (10, 19), (0, 7), (19, 12)] [2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17] [1, 2, 3, 4, 5, 8, 9, 10, 11, 14, 15, 16, 17, 18] c7_9_106 = true := rfl

private def c7_9_121 : Cert :=
  decode [19003431059524, 17903919497280, 16804407935036, 20034223407160, 20017043603508, 19999863799856, 19982683996204, 21065548496928, 21099639799836, 21116819669016,
  20051403604356, 15722340483300, 10214886546083863, 16821852373008, 17921364000780, 19020875628552, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_9_121 : checkCert 20 7 [(1, 14), (18, 5), (9, 0), (10, 19), (0, 7), (19, 12)] [2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17] [1, 2, 3, 4, 6, 8, 9, 10, 11, 13, 15, 16, 17, 18] c7_9_121 = true := rfl

private def c7_9_138 : Cert :=
  decode [19006117445700, 17903919497280, 20051403210812, 20034223407160, 20017043603508, 19999863799856, 20097162870952, 10231134207084591, 20097162870952, 10214892887869475,
  19006247469284, 10214890707879967, 19006247469284, 10214888560396315, 20051403866500, 15722336551140, 10214886546083863, 16821852242488, 16821852373540, 16821847851204,
  8612788248254483, 53105723113816, 27190118423988239, 19950935801864, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_9_138 : checkCert 20 7 [(1, 15), (18, 4), (9, 0), (10, 19), (0, 7), (19, 12)] [2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17] [1, 2, 3, 5, 6, 8, 9, 10, 11, 13, 14, 16, 17, 18] c7_9_138 = true := rfl

private def c7_9_163 : Cert :=
  decode [19003431059524, 20068583014464, 20051403210812, 20034223407160, 20017043865652, 19999863799856, 19982683996204, 21065548496928, 21099639668764, 21116819669016,
  15722340483092, 16821852045328, 17921363607564, 19020875169800, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_9_163 : checkCert 20 7 [(1, 16), (18, 3), (9, 0), (10, 19), (0, 7), (19, 12)] [2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17] [1, 2, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 17, 18] c7_9_163 = true := rfl

private def c7_9_178 : Cert :=
  decode [20085760655428, 20068583014464, 20051403212860, 20034223407160, 20017043603508, 19999863799856, 19982683996204, 19950962606112, 21099639799836, 21116819669016,
  15722340745236, 16821852373008, 17921364000780, 20094350589960, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_9_178 : checkCert 20 7 [(1, 17), (18, 2), (9, 0), (10, 19), (0, 7), (19, 12)] [2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17] [1, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 16, 18] c7_9_178 = true := rfl

private def c7_9_193 : Cert :=
  decode [19951010250752]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_9_193 : checkCert 20 7 [(1, 18), (18, 1), (9, 0), (10, 19), (0, 7), (19, 12)] [2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17] [2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 16, 17] c7_9_193 = true := rfl

private def c7_9 : Cert :=
  .C 1 (.cons 1 c7_9_1 (.cons 2 c7_9_2 (.cons 3 c7_9_5 (.cons 4 c7_9_9 (.cons 5 c7_9_15 (.cons 6 c7_9_30 (.cons 8 c7_9_45 (.cons 9 c7_9_60 (.cons 10 c7_9_75 (.cons 11 c7_9_91 (.cons
  13 c7_9_106 (.cons 14 c7_9_121 (.cons 15 c7_9_138 (.cons 16 c7_9_163 (.cons 17 c7_9_178 (.cons 18 c7_9_193 .nil))))))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_9 : checkCert 20 7 [(9, 0), (10, 19), (0, 7), (19, 12)] [1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17, 18] [1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18] c7_9 = true := by
  apply checkedC (by rfl)
  exact (checkedCCons h7_9_1 (checkedCCons h7_9_2 (checkedCCons h7_9_5 (checkedCCons h7_9_9 (checkedCCons h7_9_15 (checkedCCons h7_9_30 (checkedCCons h7_9_45 (checkedCCons h7_9_60
  (checkedCCons h7_9_75 (checkedCCons h7_9_91 (checkedCCons h7_9_106 (checkedCCons h7_9_121 (checkedCCons h7_9_138 (checkedCCons h7_9_163 (checkedCCons h7_9_178 (checkedCCons
  h7_9_193 (by rfl)))))))))))))))))

private def c7_10_1 : Cert :=
  decode [20120124588032]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_10_1 : checkCert 20 7 [(1, 1), (18, 18), (10, 0), (9, 19), (0, 7), (19, 12)] [2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17] [2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 16, 17] c7_10_1 = true := rfl

private def c7_10_2 : Cert :=
  decode [15570137842136, 20054085271876, 28317207968616451]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_10_2 : checkCert 20 7 [(1, 2), (18, 17), (10, 0), (9, 19), (0, 7), (19, 12)] [2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17] [1, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 16, 18] c7_10_2 = true := rfl

private def c7_10_5 : Cert :=
  decode [15570137579992, 20122899120532, 20054046015812, 28317207968618499]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_10_5 : checkCert 20 7 [(1, 3), (18, 16), (10, 0), (9, 19), (0, 7), (19, 12)] [2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17] [1, 2, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 17, 18] c7_10_5 = true := rfl

private def c7_10_9 : Cert :=
  decode [15570137579992, 20054045622596, 18868672266472, 55304486781156, 19006113317032, 19005983228068, 28317207968624643]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_10_9 : checkCert 20 7 [(1, 4), (18, 15), (10, 0), (9, 19), (0, 7), (19, 12)] [2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17] [1, 2, 3, 5, 6, 8, 9, 10, 11, 13, 14, 16, 17, 18] c7_10_9 = true := rfl

private def c7_10_16 : Cert :=
  decode [18868672725060, 17769161097280, 18952155693284, 10301470806116415, 20054046015816, 18934975824100, 10301473086771259, 14470626213940, 13371114586160, 11189271199788,
  20120617877536, 20120886247452, 20121154617368, 20036865818644, 16807050346512, 17923517251596, 19006073470984, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_10_16 : checkCert 20 7 [(1, 5), (18, 14), (10, 0), (9, 19), (0, 7), (19, 12)] [2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17] [1, 2, 3, 4, 6, 8, 9, 10, 11, 13, 15, 16, 17, 18] c7_10_16 = true := rfl

private def c7_10_34 : Cert :=
  decode [18868672266308, 17769160704064, 16669649141820, 16823962173768, 18934980215012, 10855626947170363, 14470626017332, 13371114455088, 11189271134252, 21202949636128,
  21203218006044, 21203486375960, 15724450218004, 16823961780240, 17923473342476, 19022984904712, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_10_34 : checkCert 20 7 [(1, 6), (18, 13), (10, 0), (9, 19), (0, 7), (19, 12)] [2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17] [1, 2, 3, 4, 5, 8, 9, 10, 11, 14, 15, 16, 17, 18] c7_10_34 = true := rfl

private def c7_10_51 : Cert :=
  decode [18868672266308, 17769161097280, 16669649141820, 15570137579576, 14470626017332, 13371114455088, 11189271134252, 21202949636128, 21101749403676, 21118929207320,
  15724450218004, 16823961780240, 17923473342476, 19022984904712, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_10_51 : checkCert 20 7 [(1, 8), (18, 11), (10, 0), (9, 19), (0, 7), (19, 12)] [2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17] [1, 2, 3, 4, 5, 6, 9, 10, 13, 14, 15, 16, 17, 18] c7_10_51 = true := rfl

private def c7_10_66 : Cert :=
  decode [18868672725060, 17769160704064, 16669649141820, 15570137579576, 14470626017332, 13371114455088, 11189271134252, 11326399774752, 11326395580444, 11326391386136,
  11326387191828, 16821584003088, 17921095630860, 19020607258632, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_10_66 : checkCert 20 7 [(1, 9), (18, 10), (10, 0), (9, 19), (0, 7), (19, 12)] [2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17] [1, 2, 3, 4, 5, 6, 8, 11, 13, 14, 15, 16, 17, 18] c7_10_66 = true := rfl

private def c7_10_81 : Cert :=
  decode [18868408025156, 17768896462912, 16669384900668, 15569873338424, 14470361776180, 13370850213936, 11189006893100, 21082191429664, 21099371233308, 21116551036952,
  15722072047636, 16821583609872, 17921095172108, 19020606734344, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_10_81 : checkCert 20 7 [(1, 10), (18, 9), (10, 0), (9, 19), (0, 7), (19, 12)] [2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17] [1, 2, 3, 4, 5, 6, 8, 11, 13, 14, 15, 16, 17, 18] c7_10_81 = true := rfl

private def c7_10_96 : Cert :=
  decode [18868408483908, 17768896856128, 18954269622500, 19020607258800, 10777696779898943, 15569873600568, 14470361972788, 13370850345008, 11189006960684, 21082191429664,
  21099371233308, 21116551036952, 15722072047636, 16821583609872, 17921095172108, 19020607258632, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_10_96 : checkCert 20 7 [(1, 11), (18, 8), (10, 0), (9, 19), (0, 7), (19, 12)] [2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17] [1, 2, 3, 4, 5, 6, 9, 10, 13, 14, 15, 16, 17, 18] c7_10_96 = true := rfl

private def c7_10_113 : Cert :=
  decode [19003699494980, 17904187932736, 16804676370492, 15705164808248, 20017312038964, 20000132235312, 19966040997932, 21082191429664, 21099371233308, 21116551036952,
  15722072047636, 16821584003088, 17921095172108, 19020606734344, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_10_113 : checkCert 20 7 [(1, 13), (18, 6), (10, 0), (9, 19), (0, 7), (19, 12)] [2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17] [1, 2, 3, 4, 5, 8, 9, 10, 11, 14, 15, 16, 17, 18] c7_10_113 = true := rfl

private def c7_10_128 : Cert :=
  decode [19003699494980, 17904187932736, 16804676370492, 20034491842616, 20017312038964, 20000132235312, 19966040997932, 19968142409760, 19968138215452, 19968134021144,
  19968129826836, 19968125634576, 19968121438220, 19020607258632, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_10_128 : checkCert 20 7 [(1, 14), (18, 5), (10, 0), (9, 19), (0, 7), (19, 12)] [2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17] [1, 2, 3, 4, 6, 8, 9, 10, 11, 13, 15, 16, 17, 18] c7_10_128 = true := rfl

private def c7_10_143 : Cert :=
  decode [19006117445700, 17904187932736, 20051671646268, 20034491842616, 20017312038964, 20000132235312, 19966041065516, 19006117445860, 10223688980891683, 19968138217500,
  19968134023192, 21135341388104, 19006247469284, 10223682639106071, 52005930533436, 28238071519512595, 19968121440268, 19968115671048, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_10_143 : checkCert 20 7 [(1, 15), (18, 4), (10, 0), (9, 19), (0, 7), (19, 12)] [2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17] [1, 2, 3, 5, 6, 8, 9, 10, 11, 13, 14, 16, 17, 18] c7_10_143 = true := rfl

private def c7_10_162 : Cert :=
  decode [19003699494980, 20068851449920, 20051671646268, 20034491842616, 20017312235572, 20000132235312, 19966040997932, 21082191429664, 19968138215452, 19968134021144,
  15722072047636, 16821583609872, 17921095172108, 19020606734344, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_10_162 : checkCert 20 7 [(1, 16), (18, 3), (10, 0), (9, 19), (0, 7), (19, 12)] [2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17] [1, 2, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 17, 18] c7_10_162 = true := rfl

private def c7_10_177 : Cert :=
  decode [20086029090884, 20068849221696, 20051669352508, 20034491842616, 20017312038964, 20000132235312, 19966040997932, 19968142409760, 19968138215452, 19968134021144,
  15722072375316, 16821584003088, 19968121438220, 19967783272456, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_10_177 : checkCert 20 7 [(1, 17), (18, 2), (10, 0), (9, 19), (0, 7), (19, 12)] [2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17] [1, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 16, 18] c7_10_177 = true := rfl

private def c7_10_192 : Cert :=
  decode [19968190119936]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_10_192 : checkCert 20 7 [(1, 18), (18, 1), (10, 0), (9, 19), (0, 7), (19, 12)] [2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17] [2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 16, 17] c7_10_192 = true := rfl

private def c7_10 : Cert :=
  .C 1 (.cons 1 c7_10_1 (.cons 2 c7_10_2 (.cons 3 c7_10_5 (.cons 4 c7_10_9 (.cons 5 c7_10_16 (.cons 6 c7_10_34 (.cons 8 c7_10_51 (.cons 9 c7_10_66 (.cons 10 c7_10_81 (.cons 11
  c7_10_96 (.cons 13 c7_10_113 (.cons 14 c7_10_128 (.cons 15 c7_10_143 (.cons 16 c7_10_162 (.cons 17 c7_10_177 (.cons 18 c7_10_192 .nil))))))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_10 : checkCert 20 7 [(10, 0), (9, 19), (0, 7), (19, 12)] [1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17, 18] [1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18] c7_10 = true := by
  apply checkedC (by rfl)
  exact (checkedCCons h7_10_1 (checkedCCons h7_10_2 (checkedCCons h7_10_5 (checkedCCons h7_10_9 (checkedCCons h7_10_16 (checkedCCons h7_10_34 (checkedCCons h7_10_51 (checkedCCons h7_10_66
  (checkedCCons h7_10_81 (checkedCCons h7_10_96 (checkedCCons h7_10_113 (checkedCCons h7_10_128 (checkedCCons h7_10_143 (checkedCCons h7_10_162 (checkedCCons h7_10_177 (checkedCCons
  h7_10_192 (by rfl)))))))))))))))))

private def c7_11_1 : Cert :=
  decode [20119856152576]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_11_1 : checkCert 20 7 [(1, 1), (18, 18), (11, 0), (8, 19), (0, 7), (19, 12)] [2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 16, 17] [2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 16, 17] c7_11_1 = true := rfl

private def c7_11_2 : Cert :=
  decode [55272773718192, 28317183272552451]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_11_2 : checkCert 20 7 [(1, 2), (18, 17), (11, 0), (8, 19), (0, 7), (19, 12)] [2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 16, 17] [1, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 16, 18] c7_11_2 = true := rfl

private def c7_11_4 : Cert :=
  decode [18885854232644, 17786340573248, 16686829011004, 15587317448760, 14487806017588, 12305962565680, 12271602892840, 20119816962084, 20120882053148, 12422732054552,
  20036861624340, 20054041427984, 20071221231628, 19006069276680, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_11_4 : checkCert 20 7 [(1, 3), (18, 16), (11, 0), (8, 19), (0, 7), (19, 12)] [2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 16, 17] [1, 2, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 17, 18] c7_11_4 = true := rfl

private def c7_11_19 : Cert :=
  decode [14487805887016, 16686829011336, 55304218411204, 28315729761667383, 53090973843700, 18885852135656, 54190441365672, 19006069278884, 28317207968626691]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_11_19 : checkCert 20 7 [(1, 4), (18, 15), (11, 0), (8, 19), (0, 7), (19, 12)] [2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 16, 17] [1, 2, 3, 5, 6, 8, 9, 10, 11, 13, 14, 16, 17, 18] c7_11_19 = true := rfl

private def c7_11_28 : Cert :=
  decode [18885852528708, 17786340900928, 16684954157684, 18954571612384, 20122224754880, 10301333533890623, 15587317645368, 20119800184884, 12305962631216, 12271602892840,
  12423537360932, 20120882053148, 20121150423064, 20036861624340, 16807046152208, 17906557714444, 19006069276680, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_11_28 : checkCert 20 7 [(1, 5), (18, 14), (11, 0), (8, 19), (0, 7), (19, 12)] [2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 16, 17] [1, 2, 3, 4, 6, 8, 9, 10, 11, 13, 15, 16, 17, 18] c7_11_28 = true := rfl

private def c7_11_46 : Cert :=
  decode [18885852135492, 17786340573248, 16686829011004, 15587317448760, 56354880422136, 18918068846820, 10855491623194679, 12305962565680, 21202144526376, 21202148720676,
  21203213811740, 21203482181656, 15724446023700, 16823957585936, 17923469148172, 19023028879368, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_11_46 : checkCert 20 7 [(1, 6), (18, 13), (11, 0), (8, 19), (0, 7), (19, 12)] [2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 16, 17] [1, 2, 3, 4, 5, 8, 9, 10, 11, 14, 15, 16, 17, 18] c7_11_46 = true := rfl

private def c7_11_63 : Cert :=
  decode [18885852135492, 17786340573248, 21230637875504, 26557904773450351, 16770585067820, 26558058185363519, 15587317448760, 14487805886516, 12305962565680, 12271602892840,
  12423537360932, 21101745209372, 21118925013016, 15724446023700, 16823957585936, 17923469148172, 19022980710408, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_11_63 : checkCert 20 7 [(1, 8), (18, 11), (11, 0), (8, 19), (0, 7), (19, 12)] [2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 16, 17] [1, 2, 3, 4, 5, 6, 9, 10, 13, 14, 15, 16, 17, 18] c7_11_63 = true := rfl

private def c7_11_81 : Cert :=
  decode [18885852135492, 17786340900928, 16686829011004, 15587317448760, 14487805886516, 12305962565680, 12271602892840, 19538823413928, 10855770660800551, 21101745209372,
  21118925013016, 15724446023700, 16823957585936, 17923469148172, 19022980710408, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_11_81 : checkCert 20 7 [(1, 9), (18, 10), (11, 0), (8, 19), (0, 7), (19, 12)] [2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 16, 17] [1, 2, 3, 4, 5, 6, 8, 11, 13, 14, 15, 16, 17, 18] c7_11_81 = true := rfl

private def c7_11_97 : Cert :=
  decode [18885588287556, 17786076332096, 16686564769852, 15587053207608, 14487541645364, 12305698324528, 19022980710568, 6353412278978603, 12409004097572, 12408995708956,
  12408991514648, 12408987320340, 18954571612328, 8612513604175891, 12408978931724, 19020299046920, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_11_97 : checkCert 20 7 [(1, 10), (18, 9), (11, 0), (8, 19), (0, 7), (19, 12)] [2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 16, 17] [1, 2, 3, 4, 5, 6, 8, 11, 13, 14, 15, 16, 17, 18] c7_11_97 = true := rfl

private def c7_11_114 : Cert :=
  decode [19023425241156, 17786076332096, 16686564769852, 15587053207608, 14487541645364, 12305698324528, 12406630121512, 12409004097572, 21099102797852, 21116282601496,
  15721803612180, 16821315174416, 17920826736652, 19020338298888, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_11_114 : checkCert 20 7 [(1, 11), (18, 8), (11, 0), (8, 19), (0, 7), (19, 12)] [2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 16, 17] [1, 2, 3, 4, 5, 6, 9, 10, 13, 14, 15, 16, 17, 18] c7_11_114 = true := rfl

private def c7_11_129 : Cert :=
  decode [19006117445700, 17904456368192, 16804944805948, 15705433243704, 20017580474420, 19983489237040, 19982952431656, 19985326407716, 21099102797852, 21116282601496,
  15721803612180, 16821315174416, 19985301241868, 19020338298888, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_11_129 : checkCert 20 7 [(1, 13), (18, 6), (11, 0), (8, 19), (0, 7), (19, 12)] [2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 16, 17] [1, 2, 3, 4, 5, 8, 9, 10, 11, 14, 15, 16, 17, 18] c7_11_129 = true := rfl

private def c7_11_144 : Cert :=
  decode [19003967930436, 17904456368192, 16804944805948, 20034760278072, 20017580474420, 19983489237040, 19982952431656, 19985326407716, 19985318019100, 19985313824792,
  19985309630484, 19985305438224, 19985301241868, 19020299046920, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_11_144 : checkCert 20 7 [(1, 14), (18, 5), (11, 0), (8, 19), (0, 7), (19, 12)] [2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 16, 17] [1, 2, 3, 4, 6, 8, 9, 10, 11, 13, 15, 16, 17, 18] c7_11_144 = true := rfl

private def c7_11_159 : Cert :=
  decode [19003967930436, 17904456368192, 55238560120892, 20034760278072, 20017580474420, 19983489237040, 19982952433704, 19982683998244, 19985318021148, 19985313826840,
  15721799811268, 8049563450476567, 52005662097980, 28246867612534803, 55169667563532, 19021906968984, 9738416431302667, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_11_159 : checkCert 20 7 [(1, 15), (18, 4), (11, 0), (8, 19), (0, 7), (19, 12)] [2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 16, 17] [1, 2, 3, 5, 6, 8, 9, 10, 11, 13, 14, 16, 17, 18] c7_11_159 = true := rfl

private def c7_11_177 : Cert :=
  decode [19003967930436, 20069119885376, 20051940081724, 20034760278072, 20017580605492, 19983489237040, 19982952431656, 19985326407716, 21099102797852, 19985313824792,
  15721803612180, 16821315174416, 17920826736652, 19020338298888, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_11_177 : checkCert 20 7 [(1, 16), (18, 3), (11, 0), (8, 19), (0, 7), (19, 12)] [2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 16, 17] [1, 2, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 17, 18] c7_11_177 = true := rfl

private def c7_11_192 : Cert :=
  decode [20051940084104, 20086297526996, 56217163661616, 28781197077254367, 19985359700360, 16821315633476, 28783191855730887, 28246890999977987]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_11_192 : checkCert 20 7 [(1, 17), (18, 2), (11, 0), (8, 19), (0, 7), (19, 12)] [2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 16, 17] [1, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 16, 18] c7_11_192 = true := rfl

private def c7_11_200 : Cert :=
  decode [19985369989120]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_11_200 : checkCert 20 7 [(1, 18), (18, 1), (11, 0), (8, 19), (0, 7), (19, 12)] [2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 16, 17] [2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 16, 17] c7_11_200 = true := rfl

private def c7_11 : Cert :=
  .C 1 (.cons 1 c7_11_1 (.cons 2 c7_11_2 (.cons 3 c7_11_4 (.cons 4 c7_11_19 (.cons 5 c7_11_28 (.cons 6 c7_11_46 (.cons 8 c7_11_63 (.cons 9 c7_11_81 (.cons 10 c7_11_97 (.cons 11
  c7_11_114 (.cons 13 c7_11_129 (.cons 14 c7_11_144 (.cons 15 c7_11_159 (.cons 16 c7_11_177 (.cons 17 c7_11_192 (.cons 18 c7_11_200 .nil))))))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_11 : checkCert 20 7 [(11, 0), (8, 19), (0, 7), (19, 12)] [1, 2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 16, 17, 18] [1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18] c7_11 = true := by
  apply checkedC (by rfl)
  exact (checkedCCons h7_11_1 (checkedCCons h7_11_2 (checkedCCons h7_11_4 (checkedCCons h7_11_19 (checkedCCons h7_11_28 (checkedCCons h7_11_46 (checkedCCons h7_11_63 (checkedCCons h7_11_81
  (checkedCCons h7_11_97 (checkedCCons h7_11_114 (checkedCCons h7_11_129 (checkedCCons h7_11_144 (checkedCCons h7_11_159 (checkedCCons h7_11_177 (checkedCCons h7_11_192 (checkedCCons
  h7_11_200 (by rfl)))))))))))))))))

private def c7_12 : Cert :=
  decode [20002549858376, 20035028713944, 28255689206925383, 19004236365892, 20069388320832, 20052208517180, 20035028713528, 20000937541684, 20000400670764, 20000132235304,
  20002506211364, 20002502017056, 20002493628440, 20002489434132, 16821046738960, 17920558301196, 19020069863432, 1077314, 19004236365892, 17904724803648, 20052208517180,
  20035028713528, 20000937476148, 20000400672812, 20000132237352, 19999863801892, 20052162380164, 10241281166936099, 20002493630488, 19006247469284, 20097169162408,
  10241274825150487, 52005395761168, 20002481047564, 19020076154888, 1077310, 19004236365892, 17904724803648, 16805213241404, 20035028713528, 20000937476148, 20000400670764,
  20000132235304, 20002506211364, 20002502017056, 20002493628440, 20002489434132, 19006247469284, 20097162870952, 8612376199827475, 20002481045516, 19020076154888, 1077306,
  19006117445700, 17803256463424, 16703744641084, 15604233207864, 13422389823540, 13506410119212, 13506141683752, 13508515659812, 13508511465504, 21116014166040, 15721535176724,
  16821046738960, 17920558301196, 19020076154888, 1077302, 19023425241156, 17803256201280, 16703744639036, 15604233076792, 13422389755956, 13506410184748, 13506141683752,
  13508515659812, 13508511465504, 13508503076888, 13508498882580, 16789862088880, 8612376199825427, 13508490493964, 19020076154888, 1077294, 18902767763524, 17803256463424,
  16703744639036, 15604233076792, 13422389755956, 13388030083116, 19031744643300, 19581370433704, 6916362232401963, 13508515659812, 13508511465504, 21118920818712, 15724441829396,
  16823953391632, 17923464953868, 19022976516104, 1077290, 18903032004676, 17803520442432, 19022977368240, 8552452547676223, 15604497317944, 13422653997108, 13388294324268,
  13371114455080, 21230767898852, 19538823413928, 10855768513318951, 13525422899232, 21118920818712, 15724441829396, 16823953391632, 17923464953868, 19022976516104, 1077286,
  18903032004676, 17803520442432, 16704008880188, 15604497449016, 13422653997108, 13388294324268, 13371114455080, 13523048923172, 21202941247520, 21118920818712, 15724441829396,
  16823953391632, 17923464953868, 19022976516104, 1077282, 21205264433220, 17803520442432, 16704008880188, 15604497317944, 13422653997108, 13388294389804, 21201876156456,
  21202673074212, 21202941247520, 21203477987352, 15724441829396, 16823953391632, 17923464953868, 19022976516104, 1077274, 18903038296132, 17803520704576, 20119523428412,
  15604497449016, 13422654062644, 13388294324268, 13371114455080, 13523048923172, 13522780487712, 13522243616792, 15707530856468, 16807041959952, 17923517251596, 19006117511176,
  1077270, 16704008880520, 16701861397192, 16703698502276, 18952696758504, 15654157812184, 10301223912605895, 19006109057188, 28315594504808839, 55281277010088, 19006065082532,
  28317207968620563, 15604497318360, 20036857430420, 20122353860772, 9177021289597239, 19006065082532, 28317207968620559, 55303910197256, 20119587717124, 1081345]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_12 : checkCert 20 7 [(12, 0), (7, 19), (0, 7), (19, 12)] [1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18] [1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18] c7_12 = true := rfl

private def c8_8_1 : Cert :=
  decode [20120657264640]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h8_8_1 : checkCert 20 8 [(1, 1), (18, 18), (8, 0), (11, 19), (0, 8), (19, 11)] [2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 16, 17] [2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 16, 17] c8_8_1 = true := rfl

private def c8_8_2 : Cert :=
  decode [20120661459576, 20121466765724, 27752778969387227, 28246890999973891]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h8_8_2 : checkCert 20 8 [(1, 2), (18, 17), (8, 0), (11, 19), (0, 8), (19, 11)] [2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 16, 17] [1, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 16, 18] c8_8_2 = true := rfl

private def c8_8_6 : Cert :=
  decode [17837838238004, 20071208648952, 20088388845748, 10301776519502299, 19985305438600, 20054054011204, 20122930577572, 10276489967700219, 20114342740436, 9739790819789035,
  19006081859748, 28317207968624643]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h8_8_6 : checkCert 20 8 [(1, 3), (18, 16), (8, 0), (11, 19), (0, 8), (19, 11)] [2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 16, 17] [1, 2, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 17, 18] c8_8_6 = true := rfl

private def c8_8_18 : Cert :=
  decode [18934438953428, 9643033796544583, 19985301243968, 19985305438268, 20121137971688, 17837880181044, 18937398034656, 20122211713208, 10301747964682299, 19985313826868,
  19985318021168, 19985326409768, 20120622137380, 20120630394908, 20121163005976, 20036874207252, 55236314071056, 17906570297356, 19006081859592, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h8_8_18 : checkCert 20 8 [(1, 4), (18, 15), (8, 0), (11, 19), (0, 8), (19, 11)] [2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 16, 17] [1, 2, 3, 5, 6, 7, 9, 10, 12, 13, 14, 16, 17, 18] c8_8_18 = true := rfl

private def c8_8_38 : Cert :=
  decode [18934441050580, 9738416430254151, 19985301243968, 19985305438268, 20121137971688, 17837838369076, 18937391743200, 20122211713208, 10301747964682299, 19985313826868,
  55307279597956, 55306107289928, 53106272567600, 20122003636476, 20122932674788, 20122272071856, 19006109057192, 28316150702028851, 19985326409768, 20120622137380, 20120630394908,
  20121163005976, 20036874207252, 16807058735120, 17906605817868, 19006081859592, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h8_8_38 : checkCert 20 8 [(1, 5), (18, 14), (8, 0), (11, 19), (0, 8), (19, 11)] [2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 16, 17] [1, 2, 3, 4, 6, 7, 9, 10, 12, 13, 15, 16, 17, 18] c8_8_38 = true := rfl

private def c8_8_65 : Cert :=
  decode [12408995711608, 20120630395444, 21205260239160, 17923517251828, 24367817198408171, 20120635048424, 17837838369076, 18937398034656, 10301747964680667, 16807058735428,
  55306575413444, 24367795723569463, 18937398034904, 18937392333268, 16807058735428, 28871493899262179, 28871497120495619]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h8_8_65 : checkCert 20 8 [(1, 6), (18, 13), (8, 0), (11, 19), (0, 8), (19, 11)] [2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 16, 17] [1, 2, 3, 4, 5, 7, 9, 10, 12, 14, 15, 16, 17, 18] c8_8_65 = true := rfl

private def c8_8_82 : Cert :=
  decode [18937349800404, 9738416430254151, 17920826736704, 12425894561852, 15721803612216, 14622292049972, 13522780487728, 21064743190568, 12425919727652, 21203767329176,
  16821315699076, 56387334046028, 56388703420672, 19020338954460, 21185782284468, 10857098611011615, 14487806019608, 15587317647380, 16686829275152, 17786340902924, 18885852530696,
  1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h8_8_82 : checkCert 20 8 [(1, 7), (18, 12), (8, 0), (11, 19), (0, 8), (19, 11)] [2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 16, 17] [1, 2, 3, 4, 5, 6, 9, 10, 13, 14, 15, 16, 17, 18] c8_8_82 = true := rfl

private def c8_8_104 : Cert :=
  decode [18937349800404, 9738416430254151, 18997657534632, 9078777404459075, 12425894561852, 21118912561640, 17837880181044, 18937391743200, 21187632038072, 10795291246600251,
  12425902950452, 12425907144752, 12425915533352, 21084573859876, 21082996670492, 21117087907864, 15722608918548, 16822120480784, 17921632043020, 18885825269768, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h8_8_104 : checkCert 20 8 [(1, 9), (18, 10), (8, 0), (11, 19), (0, 8), (19, 11)] [2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 16, 17] [1, 2, 3, 4, 5, 6, 7, 12, 13, 14, 15, 16, 17, 18] c8_8_104 = true := rfl

private def c8_8_125 : Cert :=
  decode [19022980710468, 17923469148224, 51988482228848, 16772417978676, 21168628105472, 26530225961572415, 15724446023736, 14624934461492, 13525422899248, 21202677071912,
  21082459930660, 21082996670492, 21117087907864, 15722608918548, 16822120480784, 17889390428332, 9106248988362767, 19021143605256, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h8_8_125 : checkCert 20 8 [(1, 10), (18, 9), (8, 0), (11, 19), (0, 8), (19, 11)] [2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 16, 17] [1, 2, 3, 4, 5, 6, 7, 12, 13, 14, 15, 16, 17, 18] c8_8_125 = true := rfl

private def c8_8_144 : Cert :=
  decode [19023028879428, 17906557714496, 16789597847772, 19021144457392, 28870880792678463, 15707534590008, 14608023027764, 20002502017072, 20120345313320, 21082459930660,
  21082996670492, 21117087907864, 56389626036612, 56389626036552, 21204335395120, 56389634425084, 19023028879588, 21205264433328, 21204738048168, 25995105144944663, 16822120480784,
  17921632043020, 19021143605256, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h8_8_144 : checkCert 20 8 [(1, 12), (18, 7), (8, 0), (11, 19), (0, 8), (19, 11)] [2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 16, 17] [1, 2, 3, 4, 5, 6, 9, 10, 13, 14, 15, 16, 17, 18] c8_8_144 = true := rfl

private def c8_8_168 : Cert :=
  decode [19006069276740, 17906557714496, 21082997195320, 21168628105472, 16789597847772, 51819353678012, 10795289132671039, 15707534590008, 20019681820724, 20002502017072,
  20120345313320, 21082459930660, 21082996670492, 17906549850420, 19006243274976, 6308408510648347, 15722608918548, 16822120480784, 17921632043020, 19021143605256, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h8_8_168 : checkCert 20 8 [(1, 13), (18, 6), (8, 0), (11, 19), (0, 8), (19, 11)] [2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 16, 17] [1, 2, 3, 4, 5, 7, 9, 10, 12, 14, 15, 16, 17, 18] c8_8_168 = true := rfl

private def c8_8_189 : Cert :=
  decode [19006069276740, 17906557714496, 51991451797780, 26618093476252223, 19005039509732, 26619619259189711, 16807025639672, 26618119006984255, 20036861624376, 20019681820724,
  20002502017072, 20120345313320, 21116819603944, 21067364565300, 19006069276896, 21185539080376, 6360988568789031, 19933778610204, 17906549850420, 19006061478112, 21117083713720,
  7417756682033179, 15722587947496, 15724425249076, 19006117511392, 15722604724408, 10301335647821847, 16822099509736, 16822120481076, 51871199006944, 16822116286648,
  8543656588877843, 17921611071976, 53107819086048, 17921627848888, 9106606542297103, 19022968521172, 9738828747114507, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h8_8_189 : checkCert 20 8 [(1, 14), (18, 5), (8, 0), (11, 19), (0, 8), (19, 11)] [2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 16, 17] [1, 2, 3, 4, 6, 7, 9, 10, 12, 13, 15, 16, 17, 18] c8_8_189 = true := rfl

private def c8_8_228 : Cert :=
  decode [19003119177796, 17906068947152, 9078777404459075, 55238461554748, 19006109057252, 28273286894848379, 55221233451740, 28273289780529423, 20036899766444, 28273272735930427,
  55202711732688, 55201084342604, 55204087793952, 19006069276900, 28317320711512119, 20052162576772, 16822121005384, 22626043784335411, 55149544931660, 19965223174432,
  20088449204448, 28317320711510059, 21082459930660, 21082996670492, 21117087907864, 15722608918548, 16822120480784, 17921632043020, 19021143605256, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h8_8_228 : checkCert 20 8 [(1, 15), (18, 4), (8, 0), (11, 19), (0, 8), (19, 11)] [2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 16, 17] [1, 2, 3, 5, 6, 7, 9, 10, 12, 13, 14, 16, 17, 18] c8_8_228 = true := rfl

private def c8_8_258 : Cert :=
  decode [20002502017656, 21082996671028, 55272773845208, 24375799395125739, 20036861624792, 20071221101016, 10302922202024247, 20036909597140, 24376349150939323, 28317343260094467]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h8_8_258 : checkCert 20 8 [(1, 16), (18, 3), (8, 0), (11, 19), (0, 8), (19, 11)] [2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 16, 17] [1, 2, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 17, 18] c8_8_258 = true := rfl

private def c8_8_268 : Cert :=
  decode [20036861624792, 54070224619692, 28315764859604995]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h8_8_268 : checkCert 20 8 [(1, 17), (18, 2), (8, 0), (11, 19), (0, 8), (19, 11)] [2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 16, 17] [1, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 16, 18] c8_8_268 = true := rfl

private def c8_8_271 : Cert :=
  decode [20119856152576]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h8_8_271 : checkCert 20 8 [(1, 18), (18, 1), (8, 0), (11, 19), (0, 8), (19, 11)] [2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 16, 17] [2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 16, 17] c8_8_271 = true := rfl

private def c8_8 : Cert :=
  .C 1 (.cons 1 c8_8_1 (.cons 2 c8_8_2 (.cons 3 c8_8_6 (.cons 4 c8_8_18 (.cons 5 c8_8_38 (.cons 6 c8_8_65 (.cons 7 c8_8_82 (.cons 9 c8_8_104 (.cons 10 c8_8_125 (.cons 12 c8_8_144
  (.cons 13 c8_8_168 (.cons 14 c8_8_189 (.cons 15 c8_8_228 (.cons 16 c8_8_258 (.cons 17 c8_8_268 (.cons 18 c8_8_271 .nil))))))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h8_8 : checkCert 20 8 [(8, 0), (11, 19), (0, 8), (19, 11)] [1, 2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 16, 17, 18] [1, 2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 16, 17, 18] c8_8 = true := by
  apply checkedC (by rfl)
  exact (checkedCCons h8_8_1 (checkedCCons h8_8_2 (checkedCCons h8_8_6 (checkedCCons h8_8_18 (checkedCCons h8_8_38 (checkedCCons h8_8_65 (checkedCCons h8_8_82 (checkedCCons h8_8_104
  (checkedCCons h8_8_125 (checkedCCons h8_8_144 (checkedCCons h8_8_168 (checkedCCons h8_8_189 (checkedCCons h8_8_228 (checkedCCons h8_8_258 (checkedCCons h8_8_268 (checkedCCons
  h8_8_271 (by rfl)))))))))))))))))

private def c8_9_1 : Cert :=
  decode [20122674724864]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h8_9_1 : checkCert 20 8 [(1, 1), (18, 18), (9, 0), (10, 19), (0, 8), (19, 11)] [2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17] [2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 16, 17] c8_9_1 = true := rfl

private def c8_9_2 : Cert :=
  decode [20120890442292, 20120336925224, 20088440815780, 28316039737513987]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h8_9_2 : checkCert 20 8 [(1, 2), (18, 17), (9, 0), (10, 19), (0, 8), (19, 11)] [2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17] [1, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 16, 18] c8_9_2 = true := rfl

private def c8_9_6 : Cert :=
  decode [20120890442292, 20120336925224, 20120328538504, 18851226058984, 20088445075624, 19006077665444, 28317207968624643]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h8_9_6 : checkCert 20 8 [(1, 3), (18, 16), (9, 0), (10, 19), (0, 8), (19, 11)] [2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17] [1, 2, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 17, 18] c8_9_6 = true := rfl

private def c8_9_13 : Cert :=
  decode [20120320147524, 20120324341824, 20120328538172, 20120332730424, 20120336924724, 20120341121072, 20120345313324, 20120357896224, 20120890441756, 20121158811672,
  20036870012948, 20054049816592, 17906566103052, 19006077665288, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h8_9_13 : checkCert 20 8 [(1, 4), (18, 15), (9, 0), (10, 19), (0, 8), (19, 11)] [2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17] [1, 2, 3, 5, 6, 7, 9, 10, 12, 13, 14, 16, 17, 18] c8_9_13 = true := rfl

private def c8_9_28 : Cert :=
  decode [20120320147524, 20120324341824, 20120328538172, 20120332730424, 14453446410292, 20120341119024, 20120345313324, 20120357830688, 20120890441756, 20121158811672,
  20036870012948, 16807054540816, 17906605817868, 19006117445640, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h8_9_28 : checkCert 20 8 [(1, 5), (18, 14), (9, 0), (10, 19), (0, 8), (19, 11)] [2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17] [1, 2, 3, 4, 6, 7, 9, 10, 12, 13, 15, 16, 17, 18] c8_9_28 = true := rfl

private def c8_9_43 : Cert :=
  decode [20120320147524, 20120324341824, 20120328538172, 15552958038072, 20120336924724, 20120341119024, 20120345313324, 20120357830688, 20120890441756, 20121158811672,
  15707542978580, 16807054540816, 17906566103052, 19023028879368, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h8_9_43 : checkCert 20 8 [(1, 6), (18, 13), (9, 0), (10, 19), (0, 8), (19, 11)] [2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17] [1, 2, 3, 4, 5, 7, 9, 10, 12, 14, 15, 16, 17, 18] c8_9_43 = true := rfl

private def c8_9_58 : Cert :=
  decode [19020606734404, 21202656100416, 21067368826940, 15722072047672, 14622560485428, 13523048923184, 21202677071916, 21202689589280, 21203222200348, 21118933401624,
  15724454412308, 16823965974544, 17923477536780, 19022989099016, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h8_9_58 : checkCert 20 8 [(1, 7), (18, 12), (9, 0), (10, 19), (0, 8), (19, 11)] [2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17] [1, 2, 3, 4, 5, 6, 9, 10, 13, 14, 15, 16, 17, 18] c8_9_58 = true := rfl

private def c8_9_73 : Cert :=
  decode [19020606734404, 17921095172160, 21067368826940, 15722072047672, 14622560485428, 13523048923184, 21067385602092, 21065548431392, 21099639668764, 21116819472408,
  15722340483092, 16821852045328, 17921363607564, 19020875169800, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h8_9_73 : checkCert 20 8 [(1, 9), (18, 10), (9, 0), (10, 19), (0, 8), (19, 11)] [2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17] [1, 2, 3, 4, 5, 6, 7, 12, 13, 14, 15, 16, 17, 18] c8_9_73 = true := rfl

private def c8_9_88 : Cert :=
  decode [21067360436292, 21067364630592, 18954571612388, 8526064468887615, 21067373019192, 21067377213492, 21067381407792, 21067385602092, 21065548431392, 21099639668764,
  21116819472408, 15722340483092, 16821852045328, 17921363607564, 19020875628552, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h8_9_88 : checkCert 20 8 [(1, 10), (18, 9), (9, 0), (10, 19), (0, 8), (19, 11)] [2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17] [1, 2, 3, 4, 5, 6, 7, 12, 13, 14, 15, 16, 17, 18] c8_9_88 = true := rfl

private def c8_9_104 : Cert :=
  decode [19006073471044, 17906561908800, 18954307371236, 8603857064036415, 15707538784312, 14608027222068, 20002506211376, 21064743190572, 21065548431392, 21099639668764,
  21116819472408, 15722340483092, 16821852373008, 17921363607564, 19020875169800, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h8_9_104 : checkCert 20 8 [(1, 12), (18, 7), (9, 0), (10, 19), (0, 8), (19, 11)] [2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17] [1, 2, 3, 4, 5, 6, 9, 10, 13, 14, 15, 16, 17, 18] c8_9_104 = true := rfl

private def c8_9_120 : Cert :=
  decode [19006073471044, 17906561908800, 16804407937084, 15707538784312, 20019686015028, 20002506211376, 21064743190572, 21065548431392, 21099639668764, 21116819472408,
  15722340745236, 16821852045328, 17921363607564, 19020875169800, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h8_9_120 : checkCert 20 8 [(1, 13), (18, 6), (9, 0), (10, 19), (0, 8), (19, 11)] [2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17] [1, 2, 3, 4, 5, 7, 9, 10, 12, 14, 15, 16, 17, 18] c8_9_120 = true := rfl

private def c8_9_135 : Cert :=
  decode [19006073471044, 17906561908800, 16804407937084, 20036865818680, 20019686015028, 20002506211376, 21064743190572, 21065548496928, 21099639799836, 14622829117464,
  20051403604356, 19003431583968, 15724185977016, 10301473086773271, 16821852373008, 17921364000780, 19020875628552, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h8_9_135 : checkCert 20 8 [(1, 14), (18, 5), (9, 0), (10, 19), (0, 8), (19, 11)] [2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17] [1, 2, 3, 4, 6, 7, 9, 10, 12, 13, 15, 16, 17, 18] c8_9_135 = true := rfl

private def c8_9_153 : Cert :=
  decode [19004462858788, 9731132132165703, 17903919499328, 55238461554748, 20034223409208, 20017043605556, 19006117445860, 10239930366167091, 19982683998252, 19006117445860,
  10214892854315043, 19006117511396, 10214890706831391, 21116819472408, 15722340483092, 16821852045328, 17921363607564, 19020875169800, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h8_9_153 : checkCert 20 8 [(1, 15), (18, 4), (9, 0), (10, 19), (0, 8), (19, 11)] [2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17] [1, 2, 3, 5, 6, 7, 9, 10, 12, 13, 14, 16, 17, 18] c8_9_153 = true := rfl

private def c8_9_172 : Cert :=
  decode [19006073471044, 20071269335104, 20051403212860, 20036865818680, 20017043865652, 20002506211376, 21064743190572, 21065548496928, 21099639668764, 14622829117464,
  15722340483092, 16821852045328, 17921363607564, 19020875169800, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h8_9_172 : checkCert 20 8 [(1, 16), (18, 3), (9, 0), (10, 19), (0, 8), (19, 11)] [2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17] [1, 2, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 17, 18] c8_9_172 = true := rfl

private def c8_9_187 : Cert :=
  decode [20088449204292, 20071269335104, 20054089465916, 20036865818680, 20019686015028, 20002506211376, 21064743190572, 20088449204444, 10214892854315043, 21099639799836,
  14622829117464, 15722340745236, 16821852373008, 17921364000780, 20122406289416, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h8_9_187 : checkCert 20 8 [(1, 17), (18, 2), (9, 0), (10, 19), (0, 8), (19, 11)] [2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17] [1, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 16, 18] c8_9_187 = true := rfl

private def c8_9_203 : Cert :=
  decode [20120124588032]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h8_9_203 : checkCert 20 8 [(1, 18), (18, 1), (9, 0), (10, 19), (0, 8), (19, 11)] [2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17] [2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 16, 17] c8_9_203 = true := rfl

private def c8_9 : Cert :=
  .C 1 (.cons 1 c8_9_1 (.cons 2 c8_9_2 (.cons 3 c8_9_6 (.cons 4 c8_9_13 (.cons 5 c8_9_28 (.cons 6 c8_9_43 (.cons 7 c8_9_58 (.cons 9 c8_9_73 (.cons 10 c8_9_88 (.cons 12 c8_9_104
  (.cons 13 c8_9_120 (.cons 14 c8_9_135 (.cons 15 c8_9_153 (.cons 16 c8_9_172 (.cons 17 c8_9_187 (.cons 18 c8_9_203 .nil))))))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h8_9 : checkCert 20 8 [(9, 0), (10, 19), (0, 8), (19, 11)] [1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17, 18] [1, 2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 16, 17, 18] c8_9 = true := by
  apply checkedC (by rfl)
  exact (checkedCCons h8_9_1 (checkedCCons h8_9_2 (checkedCCons h8_9_6 (checkedCCons h8_9_13 (checkedCCons h8_9_28 (checkedCCons h8_9_43 (checkedCCons h8_9_58 (checkedCCons h8_9_73
  (checkedCCons h8_9_88 (checkedCCons h8_9_104 (checkedCCons h8_9_120 (checkedCCons h8_9_135 (checkedCCons h8_9_153 (checkedCCons h8_9_172 (checkedCCons h8_9_187 (checkedCCons
  h8_9_203 (by rfl)))))))))))))))))

private def c8_10_1 : Cert :=
  decode [20120120393728]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h8_10_1 : checkCert 20 8 [(1, 1), (18, 18), (10, 0), (9, 19), (0, 8), (19, 11)] [2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17] [2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 16, 17] c8_10_1 = true := rfl

private def c8_10_2 : Cert :=
  decode [18868544340036, 20120055971904, 20088449204400, 8534860528355391, 20120066721848, 20120068554804, 20120072749104, 20120076943404, 20120618008608, 20120886444060,
  20019686277144, 20036866146324, 20054089465872, 20071269335052, 20088440815624, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h8_10_2 : checkCert 20 8 [(1, 2), (18, 17), (10, 0), (9, 19), (0, 8), (19, 11)] [2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17] [1, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 16, 18] c8_10_2 = true := rfl

private def c8_10_18 : Cert :=
  decode [13371114455672, 20019686277604, 20054045622596, 18868672266472, 55304486781156, 19006073471140, 28317207968624643]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h8_10_18 : checkCert 20 8 [(1, 3), (18, 16), (10, 0), (9, 19), (0, 8), (19, 11)] [2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17] [1, 2, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 17, 18] c8_10_18 = true := rfl

private def c8_10_25 : Cert :=
  decode [20120051777604, 20120055971904, 20120089526924, 28315861967177791, 20054046015816, 18934976020704, 20122228621496, 10301473086773307, 20120068554804, 19006117511336,
  10301477248567347, 20120076943404, 20120618008608, 20120886247452, 20121154617368, 20036865818644, 20054045622288, 17906561908748, 19006073470984, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h8_10_25 : checkCert 20 8 [(1, 4), (18, 15), (10, 0), (9, 19), (0, 8), (19, 11)] [2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17] [1, 2, 3, 5, 6, 7, 9, 10, 12, 13, 14, 16, 17, 18] c8_10_25 = true := rfl

private def c8_10_45 : Cert :=
  decode [20120051777604, 17769161097280, 20122932674788, 8534860528355391, 20054046015816, 18937391743200, 20122272071864, 10301473086773307, 14470626213940, 13371114586160,
  11189271199788, 20120617877536, 20120886247452, 20121154617368, 20036865818644, 16807050346512, 17906605817868, 19006117445640, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h8_10_45 : checkCert 20 8 [(1, 5), (18, 14), (10, 0), (9, 19), (0, 8), (19, 11)] [2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17] [1, 2, 3, 4, 6, 7, 9, 10, 12, 13, 15, 16, 17, 18] c8_10_45 = true := rfl

private def c8_10_64 : Cert :=
  decode [20120051777604, 17769161097280, 21205270724836, 10301470806116415, 15570137841720, 14470626213940, 13371114586160, 11189271199788, 20120617877536, 20120886247452,
  20121154617368, 15707538784276, 16807050346512, 17906561908748, 19006073470984, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h8_10_64 : checkCert 20 8 [(1, 6), (18, 13), (10, 0), (9, 19), (0, 8), (19, 11)] [2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17] [1, 2, 3, 4, 5, 7, 9, 10, 12, 14, 15, 16, 17, 18] c8_10_64 = true := rfl

private def c8_10_80 : Cert :=
  decode [18868672266308, 17769160704064, 18954538057956, 8534860528355391, 15570137579576, 14470626017332, 13371114455088, 11189271199788, 21202949636128, 21203218006044,
  21118929207320, 15724450218004, 16823961780240, 17923473342476, 19022984904712, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h8_10_80 : checkCert 20 8 [(1, 7), (18, 12), (10, 0), (9, 19), (0, 8), (19, 11)] [2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17] [1, 2, 3, 4, 5, 6, 9, 10, 13, 14, 15, 16, 17, 18] c8_10_80 = true := rfl

private def c8_10_96 : Cert :=
  decode [18868672268356, 17769160704064, 18954538057956, 8534860528355391, 15570137579576, 14470626017332, 13371114455088, 11189271199788, 11326399774752, 11326395580444,
  11326391386136, 11326387191828, 16821584003088, 11326378803212, 19020607258632, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h8_10_96 : checkCert 20 8 [(1, 9), (18, 10), (10, 0), (9, 19), (0, 8), (19, 11)] [2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17] [1, 2, 3, 4, 5, 6, 7, 12, 13, 14, 15, 16, 17, 18] c8_10_96 = true := rfl

private def c8_10_112 : Cert :=
  decode [18868672266308, 17769160704064, 16669385230396, 15570137579576, 14470626017332, 13371114455088, 11189271199788, 21082191429664, 21099371233308, 21116551036952,
  15722072047636, 16821583609872, 17921095172108, 19020606734344, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h8_10_112 : checkCert 20 8 [(1, 10), (18, 9), (10, 0), (9, 19), (0, 8), (19, 11)] [2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17] [1, 2, 3, 4, 5, 6, 7, 12, 13, 14, 15, 16, 17, 18] c8_10_112 = true := rfl

private def c8_10_127 : Cert :=
  decode [19003699494980, 17904187932736, 16669385230396, 15705164808248, 14605653246004, 20000132235312, 19966041063468, 21082191429664, 21099371233308, 21116551036952,
  15722072047636, 16821583609872, 19968121438220, 19020606734344, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h8_10_127 : checkCert 20 8 [(1, 12), (18, 7), (10, 0), (9, 19), (0, 8), (19, 11)] [2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17] [1, 2, 3, 4, 5, 6, 9, 10, 13, 14, 15, 16, 17, 18] c8_10_127 = true := rfl

private def c8_10_142 : Cert :=
  decode [19003699494980, 17904187932736, 16804676372540, 15705164808248, 20017312038964, 20000132235312, 19966041063468, 21082191429664, 21099371233308, 21116551036952,
  15722072047636, 16821584003088, 17921095172108, 19020606734344, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h8_10_142 : checkCert 20 8 [(1, 13), (18, 6), (10, 0), (9, 19), (0, 8), (19, 11)] [2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17] [1, 2, 3, 4, 5, 7, 9, 10, 12, 14, 15, 16, 17, 18] c8_10_142 = true := rfl

private def c8_10_157 : Cert :=
  decode [19003699494980, 17904187932736, 16804676372540, 20034491842616, 20017312038964, 20000132235312, 19966041063468, 19968142409760, 19968138215452, 19968134021144,
  19968129826836, 16823424909568, 28238071519512595, 17921095630860, 19020607258632, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h8_10_157 : checkCert 20 8 [(1, 14), (18, 5), (10, 0), (9, 19), (0, 8), (19, 11)] [2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17] [1, 2, 3, 4, 6, 7, 9, 10, 12, 13, 15, 16, 17, 18] c8_10_157 = true := rfl

private def c8_10_173 : Cert :=
  decode [19003699497028, 17904188328000, 55238461554748, 20034491844664, 20017312041012, 20000132368432, 19966040999980, 19968142411808, 21099371233308, 19968134023192,
  15722072047636, 16821583609872, 17921095172108, 19020606734344, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h8_10_173 : checkCert 20 8 [(1, 15), (18, 4), (10, 0), (9, 19), (0, 8), (19, 11)] [2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17] [1, 2, 3, 5, 6, 7, 9, 10, 12, 13, 14, 16, 17, 18] c8_10_173 = true := rfl

private def c8_10_188 : Cert :=
  decode [20000132235896, 19968138215988, 20017312236072, 19968134021604, 20034491843032, 15722072048020, 20051671648648, 16821583610180, 20071269335352, 17921095172340,
  19003699495144, 55152023767252, 19020606734500, 10301641228052483]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h8_10_188 : checkCert 20 8 [(1, 16), (18, 3), (10, 0), (9, 19), (0, 8), (19, 11)] [2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17] [1, 2, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 17, 18] c8_10_188 = true := rfl

private def c8_10_202 : Cert :=
  decode [20000132235896, 14622560748004, 20122406289572, 28316039737513987]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h8_10_202 : checkCert 20 8 [(1, 17), (18, 2), (10, 0), (9, 19), (0, 8), (19, 11)] [2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17] [1, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 16, 18] c8_10_202 = true := rfl

private def c8_10_206 : Cert :=
  decode [19968190119936]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h8_10_206 : checkCert 20 8 [(1, 18), (18, 1), (10, 0), (9, 19), (0, 8), (19, 11)] [2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17] [2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 16, 17] c8_10_206 = true := rfl

private def c8_10 : Cert :=
  .C 1 (.cons 1 c8_10_1 (.cons 2 c8_10_2 (.cons 3 c8_10_18 (.cons 4 c8_10_25 (.cons 5 c8_10_45 (.cons 6 c8_10_64 (.cons 7 c8_10_80 (.cons 9 c8_10_96 (.cons 10 c8_10_112 (.cons 12
  c8_10_127 (.cons 13 c8_10_142 (.cons 14 c8_10_157 (.cons 15 c8_10_173 (.cons 16 c8_10_188 (.cons 17 c8_10_202 (.cons 18 c8_10_206 .nil))))))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h8_10 : checkCert 20 8 [(10, 0), (9, 19), (0, 8), (19, 11)] [1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17, 18] [1, 2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 16, 17, 18] c8_10 = true := by
  apply checkedC (by rfl)
  exact (checkedCCons h8_10_1 (checkedCCons h8_10_2 (checkedCCons h8_10_18 (checkedCCons h8_10_25 (checkedCCons h8_10_45 (checkedCCons h8_10_64 (checkedCCons h8_10_80 (checkedCCons
  h8_10_96 (checkedCCons h8_10_112 (checkedCCons h8_10_127 (checkedCCons h8_10_142 (checkedCCons h8_10_157 (checkedCCons h8_10_173 (checkedCCons h8_10_188 (checkedCCons h8_10_202
  (checkedCCons h8_10_206 (by rfl)))))))))))))))))

private def c8_11_1 : Cert :=
  decode [20122626490368]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h8_11_1 : checkCert 20 8 [(1, 1), (18, 18), (11, 0), (8, 19), (0, 8), (19, 11)] [2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 16, 17] [2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 16, 17] c8_11_1 = true := rfl

private def c8_11_2 : Cert :=
  decode [20036861624724, 55272775813292, 28315764859604995]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h8_11_2 : checkCert 20 8 [(1, 2), (18, 17), (11, 0), (8, 19), (0, 8), (19, 11)] [2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 16, 17] [1, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 16, 18] c8_11_2 = true := rfl

private def c8_11_5 : Cert :=
  decode [20036862017940, 20114304991460, 8543656587823499, 20054041430340, 20121418531220, 10302922202024247, 18885852135656, 18997479344292, 28317207968624643]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h8_11_5 : checkCert 20 8 [(1, 3), (18, 16), (11, 0), (8, 19), (0, 8), (19, 11)] [2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 16, 17] [1, 2, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 17, 18] c8_11_5 = true := rfl

private def c8_11_14 : Cert :=
  decode [18885798003096, 9669422075611207, 20113816354984, 10301331252185155, 55304197702204, 16686023704864, 26557920745361471, 19005714792616, 10301335547152443, 19005714792616,
  10301337694636087, 20036862017944, 16684950159748, 17784461787440, 55255727407356, 28315738385162291, 19005714792616, 10301344137087019, 20120345313316, 20120882053148,
  20121150423064, 20036861624340, 20054041427984, 17906557714444, 19006069276680, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h8_11_14 : checkCert 20 8 [(1, 4), (18, 15), (11, 0), (8, 19), (0, 8), (19, 11)] [2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 16, 17] [1, 2, 3, 5, 6, 7, 9, 10, 12, 13, 14, 16, 17, 18] c8_11_14 = true := rfl

private def c8_11_40 : Cert :=
  decode [18885854232984, 9669559514564679, 17786340900928, 20122932674788, 8543656587823167, 15587317645368, 20071269335288, 19021143605472, 20122224492728, 7417756682033207,
  12305962631216, 12423805796392, 12423537360932, 20120882053148, 20121150423064, 20036861624340, 16807046152208, 17906605817868, 19006117445640, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h8_11_40 : checkCert 20 8 [(1, 5), (18, 14), (11, 0), (8, 19), (0, 8), (19, 11)] [2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 16, 17] [1, 2, 3, 4, 6, 7, 9, 10, 12, 13, 15, 16, 17, 18] c8_11_40 = true := rfl

private def c8_11_60 : Cert :=
  decode [12305962631800, 20120882053684, 15585711030744, 21205260239160, 17923517251828, 19023020490916, 24323847469670951, 15707534590356, 18954577903844, 8543656587823499,
  17906558238968, 21205264433624, 27683955004147939, 28871497120495619]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h8_11_60 : checkCert 20 8 [(1, 6), (18, 13), (11, 0), (8, 19), (0, 8), (19, 11)] [2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 16, 17] [1, 2, 3, 4, 5, 7, 9, 10, 12, 14, 15, 16, 17, 18] c8_11_60 = true := rfl

private def c8_11_74 : Cert :=
  decode [18885852135492, 17786340573248, 16684949963380, 21170465210624, 16787760742620, 19022981300404, 10857098611007551, 15587317645368, 14487805886516, 12305962565680,
  12423805796392, 12423537360932, 21203213811740, 21118925013016, 15724446023700, 16823957585936, 17923469148172, 19022980710408, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h8_11_74 : checkCert 20 8 [(1, 7), (18, 12), (11, 0), (8, 19), (0, 8), (19, 11)] [2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 16, 17] [1, 2, 3, 4, 5, 6, 9, 10, 13, 14, 15, 16, 17, 18] c8_11_74 = true := rfl

private def c8_11_93 : Cert :=
  decode [18885852135492, 17786340900928, 18954577903844, 8543656587823167, 15587317448760, 14487805886516, 12305962565680, 12423805796392, 21202677071908, 21101745209372,
  21118925013016, 15724446023700, 16823957585936, 17923469148172, 19022980710408, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h8_11_93 : checkCert 20 8 [(1, 9), (18, 10), (11, 0), (8, 19), (0, 8), (19, 11)] [2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 16, 17] [1, 2, 3, 4, 5, 6, 7, 12, 13, 14, 15, 16, 17, 18] c8_11_93 = true := rfl

private def c8_11_109 : Cert :=
  decode [18885588289604, 17786340573248, 16686565034044, 15587317448760, 14487805886516, 12305962565680, 12425919791144, 12425915531300, 12425907142684, 12425902948376,
  12425898754068, 12408983128080, 12425890365452, 19020299046920, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h8_11_109 : checkCert 20 8 [(1, 10), (18, 9), (11, 0), (8, 19), (0, 8), (19, 11)] [2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 16, 17] [1, 2, 3, 4, 5, 6, 7, 12, 13, 14, 15, 16, 17, 18] c8_11_109 = true := rfl

private def c8_11_124 : Cert :=
  decode [19023028879428, 17786076659776, 16686565034044, 15587053404216, 14487541776436, 12305698392112, 12409008291880, 12409004097572, 21099102797852, 21116282601496,
  15721803612180, 16821315174416, 17920826736652, 19020299046920, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h8_11_124 : checkCert 20 8 [(1, 12), (18, 7), (11, 0), (8, 19), (0, 8), (19, 11)] [2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 16, 17] [1, 2, 3, 4, 5, 6, 9, 10, 13, 14, 15, 16, 17, 18] c8_11_124 = true := rfl

private def c8_11_139 : Cert :=
  decode [19003967930436, 17904456368192, 16686565034044, 15705433243704, 20017580474420, 19983489237040, 19985330602024, 19985326407716, 21099102797852, 21116282601496,
  15721803612180, 16821315174416, 19985301241868, 19020338298888, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h8_11_139 : checkCert 20 8 [(1, 13), (18, 6), (11, 0), (8, 19), (0, 8), (19, 11)] [2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 16, 17] [1, 2, 3, 4, 5, 7, 9, 10, 12, 14, 15, 16, 17, 18] c8_11_139 = true := rfl

private def c8_11_154 : Cert :=
  decode [19003967930436, 17904456368192, 16804945070140, 20034760278072, 20017580474420, 19983489237040, 19985330602024, 19985326407716, 19985318019100, 19985313824792,
  19985309630484, 18954529669288, 8612513604175891, 19985301243916, 19021906968984, 9738416430254091, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h8_11_154 : checkCert 20 8 [(1, 14), (18, 5), (11, 0), (8, 19), (0, 8), (19, 11)] [2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 16, 17] [1, 2, 3, 4, 6, 7, 9, 10, 12, 13, 15, 16, 17, 18] c8_11_154 = true := rfl

private def c8_11_171 : Cert :=
  decode [19003967932484, 17904456370240, 55238461554748, 20034760280120, 20017580476468, 19983489304624, 19982952433704, 21064743190564, 21099102797852, 21116282601496,
  19006117511396, 10232478530799639, 55305033547792, 17920826736652, 19020338298888, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h8_11_171 : checkCert 20 8 [(1, 15), (18, 4), (11, 0), (8, 19), (0, 8), (19, 11)] [2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 16, 17] [1, 2, 3, 5, 6, 7, 9, 10, 12, 13, 14, 16, 17, 18] c8_11_171 = true := rfl

private def c8_11_187 : Cert :=
  decode [20017580605992, 19985313825252, 20034760278488, 15721803612564, 20071269335352, 17920826736884, 19003967930600, 55270672171224, 19020338299044, 28316177176479747]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h8_11_187 : checkCert 20 8 [(1, 16), (18, 3), (11, 0), (8, 19), (0, 8), (19, 11)] [2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 16, 17] [1, 2, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 17, 18] c8_11_187 = true := rfl

private def c8_11_197 : Cert :=
  decode [20071269335352, 20086299623828, 28299684502046939, 28246890999975939]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h8_11_197 : checkCert 20 8 [(1, 17), (18, 2), (11, 0), (8, 19), (0, 8), (19, 11)] [2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 16, 17] [1, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 16, 18] c8_11_197 = true := rfl

private def c8_11_201 : Cert :=
  decode [19985369989120]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h8_11_201 : checkCert 20 8 [(1, 18), (18, 1), (11, 0), (8, 19), (0, 8), (19, 11)] [2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 16, 17] [2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 16, 17] c8_11_201 = true := rfl

private def c8_11 : Cert :=
  .C 1 (.cons 1 c8_11_1 (.cons 2 c8_11_2 (.cons 3 c8_11_5 (.cons 4 c8_11_14 (.cons 5 c8_11_40 (.cons 6 c8_11_60 (.cons 7 c8_11_74 (.cons 9 c8_11_93 (.cons 10 c8_11_109 (.cons 12
  c8_11_124 (.cons 13 c8_11_139 (.cons 14 c8_11_154 (.cons 15 c8_11_171 (.cons 16 c8_11_187 (.cons 17 c8_11_197 (.cons 18 c8_11_201 .nil))))))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h8_11 : checkCert 20 8 [(11, 0), (8, 19), (0, 8), (19, 11)] [1, 2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 16, 17, 18] [1, 2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 16, 17, 18] c8_11 = true := by
  apply checkedC (by rfl)
  exact (checkedCCons h8_11_1 (checkedCCons h8_11_2 (checkedCCons h8_11_5 (checkedCCons h8_11_14 (checkedCCons h8_11_40 (checkedCCons h8_11_60 (checkedCCons h8_11_74 (checkedCCons h8_11_93
  (checkedCCons h8_11_109 (checkedCCons h8_11_124 (checkedCCons h8_11_139 (checkedCCons h8_11_154 (checkedCCons h8_11_171 (checkedCCons h8_11_187 (checkedCCons h8_11_197
  (checkedCCons h8_11_201 (by rfl)))))))))))))))))

private def c9_9_1 : Cert :=
  decode [20120388829184]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h9_9_1 : checkCert 20 9 [(1, 1), (18, 18), (9, 0), (10, 19), (0, 9), (19, 10)] [2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17] [2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17] c9_9_1 = true := rfl

private def c9_9_2 : Cert :=
  decode [20036870013332, 20120384635112, 20068849221876, 10284048237725875, 28316037590030339]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h9_9_2 : checkCert 20 9 [(1, 2), (18, 17), (9, 0), (10, 19), (0, 9), (19, 10)] [2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17] [1, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 18] c9_9_2 = true := rfl

private def c9_9_7 : Cert :=
  decode [19967776981380, 9738550647982151, 17921095172160, 19968125634620, 15722072047672, 19968134023220, 19968138217520, 21082191429676, 20120357830688, 20120890441756,
  20017312237592, 20036870012948, 20054049816592, 20071229620236, 19006077665288, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h9_9_7 : checkCert 20 9 [(1, 3), (18, 16), (9, 0), (10, 19), (0, 9), (19, 10)] [2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17] [1, 2, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 17, 18] c9_9_7 = true := rfl

private def c9_9_23 : Cert :=
  decode [20122395804036, 9738550647982151, 19968121440320, 19968125634620, 19006109057192, 8049700888381499, 19968134023220, 19006109057192, 6923801048647731, 19968142411820,
  19006109057192, 10776352487639075, 20120890441756, 20019690209304, 20036870012948, 20054049816592, 17906566103052, 19006077665288, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h9_9_23 : checkCert 20 9 [(1, 4), (18, 15), (9, 0), (10, 19), (0, 9), (19, 10)] [2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17] [1, 2, 3, 5, 6, 7, 8, 11, 12, 13, 14, 16, 17, 18] c9_9_23 = true := rfl

private def c9_9_42 : Cert :=
  decode [20122402095752, 20122402095732, 10301604183937095, 19968121440320, 19968125634620, 15656036860292, 54121726083292, 10301610525724731, 20121427181976, 16721151132036,
  18920174387420, 7400164563097655, 19968138217520, 19968142411820, 20120357830688, 20120890441756, 20019690209304, 20036870012948, 16807054540816, 17906566103052, 19006077665288,
  1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h9_9_42 : checkCert 20 9 [(1, 5), (18, 14), (9, 0), (10, 19), (0, 9), (19, 10)] [2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17] [1, 2, 3, 4, 6, 7, 8, 11, 12, 13, 15, 16, 17, 18] c9_9_42 = true := rfl

private def c9_9_64 : Cert :=
  decode [18951887257988, 9738550647982151, 17921095172160, 19968125634620, 15722072047672, 14622560485428, 13523048923184, 21082191429676, 20120357830688, 20120890441756,
  20019690209304, 15707542978580, 16807054540816, 17906566103052, 19006077665288, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h9_9_64 : checkCert 20 9 [(1, 6), (18, 13), (9, 0), (10, 19), (0, 9), (19, 10)] [2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17] [1, 2, 3, 4, 5, 7, 8, 11, 12, 14, 15, 16, 17, 18] c9_9_64 = true := rfl

private def c9_9_80 : Cert :=
  decode [21204733854084, 9738550647982151, 11309467371584, 18951887388900, 8612650808248383, 15722072047672, 14622560485428, 13523048923184, 21082191429676, 20120357830688,
  20120890441756, 14608031416344, 15707542978580, 16807054540816, 17906566103052, 19006077665288, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h9_9_80 : checkCert 20 9 [(1, 7), (18, 12), (9, 0), (10, 19), (0, 9), (19, 10)] [2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17] [1, 2, 3, 4, 5, 6, 8, 11, 13, 14, 15, 16, 17, 18] c9_9_80 = true := rfl

private def c9_9_97 : Cert :=
  decode [17906459017464, 9651964377827399, 17921095172160, 18951887257828, 8612650808248383, 15722072047672, 14622560485428, 13523048923184, 21082191429676, 19005710598312,
  10777705402337315, 13371114588188, 14470626215960, 15570137843732, 19005710598312, 5236158175905811, 17769161099276, 18868672727048, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h9_9_97 : checkCert 20 9 [(1, 8), (18, 11), (9, 0), (10, 19), (0, 9), (19, 10)] [2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17] [1, 2, 3, 4, 5, 6, 7, 12, 13, 14, 15, 16, 17, 18] c9_9_97 = true := rfl

private def c9_9_116 : Cert :=
  decode [18954265428356, 9739768271210567, 17923473342528, 18954265428196, 8613868431476799, 15724450218040, 14624938655796, 13525427093552, 21202949636140, 21065548431392,
  21099639668764, 14622828920856, 15722340483092, 16821852045328, 10209955809292, 19020875169800, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h9_9_116 : checkCert 20 9 [(1, 11), (18, 8), (9, 0), (10, 19), (0, 9), (19, 10)] [2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17] [1, 2, 3, 4, 5, 6, 7, 12, 13, 14, 15, 16, 17, 18] c9_9_116 = true := rfl

private def c9_9_133 : Cert :=
  decode [19005710598532, 9731109617141831, 17906561908800, 18954265428196, 8605209777408063, 15707538784312, 14608027222068, 20002506211376, 20120617877548, 21065548431392,
  21099639668764, 14622828920856, 15722340483092, 18952155693224, 10214884265429011, 17921363607564, 19020875169800, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h9_9_133 : checkCert 20 9 [(1, 12), (18, 7), (9, 0), (10, 19), (0, 9), (19, 10)] [2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17] [1, 2, 3, 4, 5, 6, 8, 11, 13, 14, 15, 16, 17, 18] c9_9_133 = true := rfl

private def c9_9_151 : Cert :=
  decode [19022890467716, 9731109617141831, 17906561908800, 18954265428196, 8605209777408063, 15707538784312, 20019686015028, 20002506211376, 20120617877548, 21065548431392,
  21099639668764, 14622828920856, 16807051002244, 54190445560028, 15690363109556, 10301473086773271, 16821852045328, 17921363607564, 19020875169800, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h9_9_151 : checkCert 20 9 [(1, 13), (18, 6), (9, 0), (10, 19), (0, 9), (19, 10)] [2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17] [1, 2, 3, 4, 5, 7, 8, 11, 12, 14, 15, 16, 17, 18] c9_9_151 = true := rfl

private def c9_9_171 : Cert :=
  decode [19005670752964, 9731130019285063, 17906561908800, 19005041606884, 8605209777408063, 20036865818680, 20019686015028, 20002506211376, 20120617877548, 19950962608160,
  19950958413852, 19950954219544, 20054046278020, 55272777318620, 10301473086771223, 20122395803816, 10214884265429011, 19950941636620, 18954538058056, 9660759363553291, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h9_9_171 : checkCert 20 9 [(1, 14), (18, 5), (9, 0), (10, 19), (0, 9), (19, 10)] [2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17] [1, 2, 3, 4, 6, 7, 8, 11, 12, 13, 15, 16, 17, 18] c9_9_171 = true := rfl

private def c9_9_192 : Cert :=
  decode [19006113251576, 9731127837198407, 20122666336484, 9168159697274947, 19005041606884, 10267671358605375, 19006113251556, 10258875299137595, 19006113251556, 10250079239669815,
  19004194423012, 10241283180202035, 20122402095272, 10785148580661295, 19006113251556, 10214892855363619, 19006065606884, 10214890707879967, 14622828920856, 15722340483092,
  16821852045328, 17921363607564, 19020875169800, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h9_9_192 : checkCert 20 9 [(1, 15), (18, 4), (9, 0), (10, 19), (0, 9), (19, 10)] [2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17] [1, 2, 3, 5, 6, 7, 8, 11, 12, 13, 14, 16, 17, 18] c9_9_192 = true := rfl

private def c9_9_216 : Cert :=
  decode [19003431587908, 20071225425984, 20088405164260, 10267671358605375, 20036865818680, 20017043867700, 20002506211376, 20120617877548, 19950962608160, 21099639668764,
  19950954219544, 15722340483092, 16821852045328, 17921363607564, 19020875169800, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h9_9_216 : checkCert 20 9 [(1, 16), (18, 3), (9, 0), (10, 19), (0, 9), (19, 10)] [2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17] [1, 2, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 17, 18] c9_9_216 = true := rfl

private def c9_9_232 : Cert :=
  decode [20088405164252, 10250079071898155, 20088405164252, 10214888560396775, 20034215018700, 10258887111346651, 20088440815848, 55270113870048, 54053044816044, 54207326322852,
  28229304249754063, 15722336288988, 15690363109556, 10301473086771607, 20088405360852, 10267685318297995, 20654980204764, 10214884265429319, 55297741883696, 55272135524560,
  20618598877376, 27112208992309503, 20088440815848, 54053044816044, 19946240278692, 28315900151095299]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h9_9_232 : checkCert 20 9 [(1, 17), (18, 2), (9, 0), (10, 19), (0, 9), (19, 10)] [2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17] [1, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 18] c9_9_232 = true := rfl

private def c9_9_258 : Cert :=
  decode [20114175232468, 20085760655576, 20120116199592, 10301501641594883]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h9_9_258 : checkCert 20 9 [(1, 18), (18, 1), (9, 0), (10, 19), (0, 9), (19, 10)] [2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17] [2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17] c9_9_258 = true := rfl

private def c9_9 : Cert :=
  .C 1 (.cons 1 c9_9_1 (.cons 2 c9_9_2 (.cons 3 c9_9_7 (.cons 4 c9_9_23 (.cons 5 c9_9_42 (.cons 6 c9_9_64 (.cons 7 c9_9_80 (.cons 8 c9_9_97 (.cons 11 c9_9_116 (.cons 12 c9_9_133
  (.cons 13 c9_9_151 (.cons 14 c9_9_171 (.cons 15 c9_9_192 (.cons 16 c9_9_216 (.cons 17 c9_9_232 (.cons 18 c9_9_258 .nil))))))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h9_9 : checkCert 20 9 [(9, 0), (10, 19), (0, 9), (19, 10)] [1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17, 18] [1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17, 18] c9_9 = true := by
  apply checkedC (by rfl)
  exact (checkedCCons h9_9_1 (checkedCCons h9_9_2 (checkedCCons h9_9_7 (checkedCCons h9_9_23 (checkedCCons h9_9_42 (checkedCCons h9_9_64 (checkedCCons h9_9_80 (checkedCCons h9_9_97
  (checkedCCons h9_9_116 (checkedCCons h9_9_133 (checkedCCons h9_9_151 (checkedCCons h9_9_171 (checkedCCons h9_9_192 (checkedCCons h9_9_216 (checkedCCons h9_9_232 (checkedCCons
  h9_9_258 (by rfl)))))))))))))))))

private def c9_10_1 : Cert :=
  decode [20036866146712, 19020877267172, 20088445010100, 20088440815784, 10214915403948035]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h9_10_1 : checkCert 20 9 [(1, 1), (18, 18), (10, 0), (9, 19), (0, 9), (19, 10)] [2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17] [2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17] c9_10_1 = true := rfl

private def c9_10_6 : Cert :=
  decode [20120116199492, 17769161097280, 16669649469500, 15570137841720, 14470626213940, 13371114586160, 20085716615344, 10214892855363631, 20120617877536, 20120886247452,
  20019686015000, 20036865818644, 20054046015504, 20071225425932, 20088440815624, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h9_10_6 : checkCert 20 9 [(1, 2), (18, 17), (10, 0), (9, 19), (0, 9), (19, 10)] [2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17] [1, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 18] c9_10_6 = true := rfl

private def c9_10_22 : Cert :=
  decode [18868672725060, 17921363607616, 16669649469500, 15722340483128, 14470626213940, 13523317358640, 11189271199788, 20120617877536, 20120886247452, 20019686277144,
  20036865818644, 20054045622288, 20071225425932, 19006073470984, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h9_10_22 : checkCert 20 9 [(1, 3), (18, 16), (10, 0), (9, 19), (0, 9), (19, 10)] [2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17] [1, 2, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 17, 18] c9_10_22 = true := rfl

private def c9_10_37 : Cert :=
  decode [20120051777604, 20120055971904, 51854027524156, 19006109057192, 8049838327334971, 19006109057192, 7486888407468087, 20120072749104, 20120076943404, 20120618008608,
  20120886247452, 20019686015000, 20036865818644, 20054045622288, 17906561908748, 19006073470984, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h9_10_37 : checkCert 20 9 [(1, 4), (18, 15), (10, 0), (9, 19), (0, 9), (19, 10)] [2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17] [1, 2, 3, 5, 6, 7, 8, 11, 12, 13, 14, 16, 17, 18] c9_10_37 = true := rfl

private def c9_10_54 : Cert :=
  decode [20120051777604, 20120055971904, 20122664239332, 10214884265429055, 20054046015816, 15687985201372, 10301473086771259, 20120068554804, 20120072749104, 20120076943404,
  20120617877536, 20120886247452, 20019686015000, 20036865818644, 16807050346512, 17906561908748, 19006073470984, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h9_10_54 : checkCert 20 9 [(1, 5), (18, 14), (10, 0), (9, 19), (0, 9), (19, 10)] [2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17] [1, 2, 3, 4, 6, 7, 8, 11, 12, 13, 15, 16, 17, 18] c9_10_54 = true := rfl

private def c9_10_72 : Cert :=
  decode [18868672725060, 17921363607616, 18952155824356, 8612788247201855, 15570137841720, 14622828920884, 13523317358640, 21065548431404, 20120617877536, 20120886247452,
  20019686015000, 15707538784276, 16807050346512, 17906561908748, 19006073470984, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h9_10_72 : checkCert 20 9 [(1, 6), (18, 13), (10, 0), (9, 19), (0, 9), (19, 10)] [2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17] [1, 2, 3, 4, 5, 7, 8, 11, 12, 14, 15, 16, 17, 18] c9_10_72 = true := rfl

private def c9_10_88 : Cert :=
  decode [18868672725060, 17921363607616, 16669649469500, 15722340483128, 14622828920884, 13523317358640, 21065548431404, 20120617877536, 20120886247452, 14608027222040,
  15707538784276, 16807050346512, 17906561908748, 19006073470984, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h9_10_88 : checkCert 20 9 [(1, 7), (18, 12), (10, 0), (9, 19), (0, 9), (19, 10)] [2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17] [1, 2, 3, 4, 5, 6, 8, 11, 13, 14, 15, 16, 17, 18] c9_10_88 = true := rfl

private def c9_10_103 : Cert :=
  decode [18952155693444, 9738688086935623, 17769161097280, 16669649469500, 15722340483128, 14622828920884, 13523317358640, 21065548431404, 21202949636128, 21101749403676,
  14624938655768, 15724450218004, 16823961780240, 17923473342476, 19022984904712, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h9_10_103 : checkCert 20 9 [(1, 8), (18, 11), (10, 0), (9, 19), (0, 9), (19, 10)] [2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17] [1, 2, 3, 4, 5, 6, 7, 12, 13, 14, 15, 16, 17, 18] c9_10_103 = true := rfl

private def c9_10_119 : Cert :=
  decode [18868408483908, 17768896856128, 16669385228348, 15569873600568, 14470361972788, 13370850345008, 11189006960684, 21082191429664, 21099371233308, 14622560485400,
  15722072047636, 16821583609872, 17921095172108, 11309463175176, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h9_10_119 : checkCert 20 9 [(1, 11), (18, 8), (10, 0), (9, 19), (0, 9), (19, 10)] [2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17] [1, 2, 3, 4, 5, 6, 7, 12, 13, 14, 15, 16, 17, 18] c9_10_119 = true := rfl

private def c9_10_134 : Cert :=
  decode [19003699953732, 17906566103104, 16804676698172, 15707542978616, 14608031416372, 20002510405680, 20120357830700, 21082191429664, 21099371233308, 14622560485400,
  15722072047636, 16821583609872, 19968121438220, 19020606734344, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h9_10_134 : checkCert 20 9 [(1, 12), (18, 7), (10, 0), (9, 19), (0, 9), (19, 10)] [2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17] [1, 2, 3, 4, 5, 6, 8, 11, 13, 14, 15, 16, 17, 18] c9_10_134 = true := rfl

private def c9_10_149 : Cert :=
  decode [19003699953732, 17906566103104, 16804676698172, 15707542978616, 20019690209332, 20002510405680, 20120357830700, 21082191429664, 21099371233308, 14622560485400,
  15722072047636, 16821584003088, 17921095172108, 19020606734344, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h9_10_149 : checkCert 20 9 [(1, 13), (18, 6), (10, 0), (9, 19), (0, 9), (19, 10)] [2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17] [1, 2, 3, 4, 5, 7, 8, 11, 12, 14, 15, 16, 17, 18] c9_10_149 = true := rfl

private def c9_10_164 : Cert :=
  decode [19003699953732, 17906566103104, 16804676698172, 20036870012984, 20019690209332, 20002510405680, 20120357830700, 19968142409760, 19968138215452, 19968134021144,
  19968129826836, 19968125634576, 19968121438220, 19968117243912, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h9_10_164 : checkCert 20 9 [(1, 14), (18, 5), (10, 0), (9, 19), (0, 9), (19, 10)] [2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17] [1, 2, 3, 4, 6, 7, 8, 11, 12, 13, 15, 16, 17, 18] c9_10_164 = true := rfl

private def c9_10_179 : Cert :=
  decode [19003699953732, 17904188325952, 55152524658748, 20034492104760, 20017312235572, 20000132366384, 19966041063468, 19968142409760, 21099371233308, 19968134021144,
  15722072047636, 16821583609872, 17921095172108, 19020606734344, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h9_10_179 : checkCert 20 9 [(1, 15), (18, 4), (10, 0), (9, 19), (0, 9), (19, 10)] [2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17] [1, 2, 3, 5, 6, 7, 8, 11, 12, 13, 14, 16, 17, 18] c9_10_179 = true := rfl

private def c9_10_194 : Cert :=
  decode [19003699953732, 20071229620288, 20051671973948, 20036870012984, 20017312235572, 20002510405680, 20120357830700, 21082191429664, 19968138215452, 19968134023192,
  15722072047636, 16821583609872, 17921095172108, 19020606734344, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h9_10_194 : checkCert 20 9 [(1, 16), (18, 3), (10, 0), (9, 19), (0, 9), (19, 10)] [2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17] [1, 2, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 17, 18] c9_10_194 = true := rfl

private def c9_10_209 : Cert :=
  decode [20086024896580, 20071229489216, 20051671973948, 20034492104760, 20017312235572, 20000132366384, 19966041063468, 19968142409760, 19968138217500, 19968134021144,
  19968129826836, 16821584003088, 19968121438220, 20120384634888, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h9_10_209 : checkCert 20 9 [(1, 17), (18, 2), (10, 0), (9, 19), (0, 9), (19, 10)] [2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17] [1, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 18] c9_10_209 = true := rfl

private def c9_10_224 : Cert :=
  decode [20034492105172, 20088409358564, 20086029091032, 20120384635048, 10301639080550403]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h9_10_224 : checkCert 20 9 [(1, 18), (18, 1), (10, 0), (9, 19), (0, 9), (19, 10)] [2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17] [2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17] c9_10_224 = true := rfl

private def c9_10 : Cert :=
  .C 1 (.cons 1 c9_10_1 (.cons 2 c9_10_6 (.cons 3 c9_10_22 (.cons 4 c9_10_37 (.cons 5 c9_10_54 (.cons 6 c9_10_72 (.cons 7 c9_10_88 (.cons 8 c9_10_103 (.cons 11 c9_10_119 (.cons 12
  c9_10_134 (.cons 13 c9_10_149 (.cons 14 c9_10_164 (.cons 15 c9_10_179 (.cons 16 c9_10_194 (.cons 17 c9_10_209 (.cons 18 c9_10_224 .nil))))))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h9_10 : checkCert 20 9 [(10, 0), (9, 19), (0, 9), (19, 10)] [1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17, 18] [1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17, 18] c9_10 = true := by
  apply checkedC (by rfl)
  exact (checkedCCons h9_10_1 (checkedCCons h9_10_6 (checkedCCons h9_10_22 (checkedCCons h9_10_37 (checkedCCons h9_10_54 (checkedCCons h9_10_72 (checkedCCons h9_10_88 (checkedCCons
  h9_10_103 (checkedCCons h9_10_119 (checkedCCons h9_10_134 (checkedCCons h9_10_149 (checkedCCons h9_10_164 (checkedCCons h9_10_179 (checkedCCons h9_10_194 (checkedCCons h9_10_209
  (checkedCCons h9_10_224 (by rfl)))))))))))))))))
private lemma solve_v0_inv0 (a z : Nat) (hz : z < 20) (cert : Cert)
    (check : checkCert 20 a [(z, 0), (19-z, 19), (0, a), (19, 19-a)]
      (((List.range 20).filter (fun x => x != 0 && x != 19)).filter (fun x => x != z && x != 19-z))
      (((List.range 20).filter (fun x => x != a && x != 19-a)).filter (fun x => x != 0 && x != 19))
      cert = true)
    (σ : Equiv.Perm (Fin 20)) (hsym : CentralSym 20 σ)
    (h0 : (σ 0).val = a) (hzero : (σ⁻¹ 0).val = z)
    (hd4 : a ≤ (σ⁻¹ 0).val ∧ (σ⁻¹ 0).val ≤ 19-a) : HasGoodSwap 20 σ := by
  have hpre : σ⁻¹ 0 = ⟨z, hz⟩ := Fin.ext hzero
  have hσz : (σ ⟨z,hz⟩).val = 0 := by
    rw [← hpre]
    simp
  exact checkCert_sound 20 a ⟨10,rfl⟩ σ hsym (by omega) hd4 _ _ _ cert
    (matches_step hsym (matches_init (by omega) hsym h0) hz hσz) check

private lemma solve_a1 (σ : Equiv.Perm (Fin 20)) (hsym : CentralSym 20 σ)
    (h0 : (σ 0).val = 1) (hd4 : 1 ≤ (σ⁻¹ 0).val ∧ (σ⁻¹ 0).val ≤ 18) : HasGoodSwap 20 σ := by
  have hcases : (σ⁻¹ 0).val = 1 ∨ (σ⁻¹ 0).val = 2 ∨ (σ⁻¹ 0).val = 3 ∨ (σ⁻¹ 0).val = 4 ∨ (σ⁻¹ 0).val = 5 ∨ (σ⁻¹ 0).val = 6 ∨ (σ⁻¹ 0).val = 7 ∨ (σ⁻¹ 0).val = 8 ∨ (σ⁻¹ 0).val = 9 ∨ (σ⁻¹ 0).val = 10 ∨ (σ⁻¹ 0).val = 11 ∨ (σ⁻¹ 0).val = 12 ∨ (σ⁻¹ 0).val = 13 ∨ (σ⁻¹ 0).val = 14 ∨ (σ⁻¹ 0).val = 15 ∨ (σ⁻¹ 0).val = 16 ∨ (σ⁻¹ 0).val = 17 ∨ (σ⁻¹ 0).val = 18 := by omega
  rcases hcases with hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz
  · exact solve_v0_inv0 1 1 (by decide) c1_1 h1_1 σ hsym h0 hz hd4
  · exact solve_v0_inv0 1 2 (by decide) c1_2 h1_2 σ hsym h0 hz hd4
  · exact solve_v0_inv0 1 3 (by decide) c1_3 h1_3 σ hsym h0 hz hd4
  · exact solve_v0_inv0 1 4 (by decide) c1_4 h1_4 σ hsym h0 hz hd4
  · exact solve_v0_inv0 1 5 (by decide) c1_5 h1_5 σ hsym h0 hz hd4
  · exact solve_v0_inv0 1 6 (by decide) c1_6 h1_6 σ hsym h0 hz hd4
  · exact solve_v0_inv0 1 7 (by decide) c1_7 h1_7 σ hsym h0 hz hd4
  · exact solve_v0_inv0 1 8 (by decide) c1_8 h1_8 σ hsym h0 hz hd4
  · exact solve_v0_inv0 1 9 (by decide) c1_9 h1_9 σ hsym h0 hz hd4
  · exact solve_v0_inv0 1 10 (by decide) c1_10 h1_10 σ hsym h0 hz hd4
  · exact solve_v0_inv0 1 11 (by decide) c1_11 h1_11 σ hsym h0 hz hd4
  · exact solve_v0_inv0 1 12 (by decide) c1_12 h1_12 σ hsym h0 hz hd4
  · exact solve_v0_inv0 1 13 (by decide) c1_13 h1_13 σ hsym h0 hz hd4
  · exact solve_v0_inv0 1 14 (by decide) c1_14 h1_14 σ hsym h0 hz hd4
  · exact solve_v0_inv0 1 15 (by decide) c1_15 h1_15 σ hsym h0 hz hd4
  · exact solve_v0_inv0 1 16 (by decide) c1_16 h1_16 σ hsym h0 hz hd4
  · exact solve_v0_inv0 1 17 (by decide) c1_17 h1_17 σ hsym h0 hz hd4
  · exact solve_v0_inv0 1 18 (by decide) c1_18 h1_18 σ hsym h0 hz hd4

private lemma solve_a2 (σ : Equiv.Perm (Fin 20)) (hsym : CentralSym 20 σ)
    (h0 : (σ 0).val = 2) (hd4 : 2 ≤ (σ⁻¹ 0).val ∧ (σ⁻¹ 0).val ≤ 17) : HasGoodSwap 20 σ := by
  have hcases : (σ⁻¹ 0).val = 2 ∨ (σ⁻¹ 0).val = 3 ∨ (σ⁻¹ 0).val = 4 ∨ (σ⁻¹ 0).val = 5 ∨ (σ⁻¹ 0).val = 6 ∨ (σ⁻¹ 0).val = 7 ∨ (σ⁻¹ 0).val = 8 ∨ (σ⁻¹ 0).val = 9 ∨ (σ⁻¹ 0).val = 10 ∨ (σ⁻¹ 0).val = 11 ∨ (σ⁻¹ 0).val = 12 ∨ (σ⁻¹ 0).val = 13 ∨ (σ⁻¹ 0).val = 14 ∨ (σ⁻¹ 0).val = 15 ∨ (σ⁻¹ 0).val = 16 ∨ (σ⁻¹ 0).val = 17 := by omega
  rcases hcases with hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz
  · exact solve_v0_inv0 2 2 (by decide) c2_2 h2_2 σ hsym h0 hz hd4
  · exact solve_v0_inv0 2 3 (by decide) c2_3 h2_3 σ hsym h0 hz hd4
  · exact solve_v0_inv0 2 4 (by decide) c2_4 h2_4 σ hsym h0 hz hd4
  · exact solve_v0_inv0 2 5 (by decide) c2_5 h2_5 σ hsym h0 hz hd4
  · exact solve_v0_inv0 2 6 (by decide) c2_6 h2_6 σ hsym h0 hz hd4
  · exact solve_v0_inv0 2 7 (by decide) c2_7 h2_7 σ hsym h0 hz hd4
  · exact solve_v0_inv0 2 8 (by decide) c2_8 h2_8 σ hsym h0 hz hd4
  · exact solve_v0_inv0 2 9 (by decide) c2_9 h2_9 σ hsym h0 hz hd4
  · exact solve_v0_inv0 2 10 (by decide) c2_10 h2_10 σ hsym h0 hz hd4
  · exact solve_v0_inv0 2 11 (by decide) c2_11 h2_11 σ hsym h0 hz hd4
  · exact solve_v0_inv0 2 12 (by decide) c2_12 h2_12 σ hsym h0 hz hd4
  · exact solve_v0_inv0 2 13 (by decide) c2_13 h2_13 σ hsym h0 hz hd4
  · exact solve_v0_inv0 2 14 (by decide) c2_14 h2_14 σ hsym h0 hz hd4
  · exact solve_v0_inv0 2 15 (by decide) c2_15 h2_15 σ hsym h0 hz hd4
  · exact solve_v0_inv0 2 16 (by decide) c2_16 h2_16 σ hsym h0 hz hd4
  · exact solve_v0_inv0 2 17 (by decide) c2_17 h2_17 σ hsym h0 hz hd4

private lemma solve_a3 (σ : Equiv.Perm (Fin 20)) (hsym : CentralSym 20 σ)
    (h0 : (σ 0).val = 3) (hd4 : 3 ≤ (σ⁻¹ 0).val ∧ (σ⁻¹ 0).val ≤ 16) : HasGoodSwap 20 σ := by
  have hcases : (σ⁻¹ 0).val = 3 ∨ (σ⁻¹ 0).val = 4 ∨ (σ⁻¹ 0).val = 5 ∨ (σ⁻¹ 0).val = 6 ∨ (σ⁻¹ 0).val = 7 ∨ (σ⁻¹ 0).val = 8 ∨ (σ⁻¹ 0).val = 9 ∨ (σ⁻¹ 0).val = 10 ∨ (σ⁻¹ 0).val = 11 ∨ (σ⁻¹ 0).val = 12 ∨ (σ⁻¹ 0).val = 13 ∨ (σ⁻¹ 0).val = 14 ∨ (σ⁻¹ 0).val = 15 ∨ (σ⁻¹ 0).val = 16 := by omega
  rcases hcases with hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz
  · exact solve_v0_inv0 3 3 (by decide) c3_3 h3_3 σ hsym h0 hz hd4
  · exact solve_v0_inv0 3 4 (by decide) c3_4 h3_4 σ hsym h0 hz hd4
  · exact solve_v0_inv0 3 5 (by decide) c3_5 h3_5 σ hsym h0 hz hd4
  · exact solve_v0_inv0 3 6 (by decide) c3_6 h3_6 σ hsym h0 hz hd4
  · exact solve_v0_inv0 3 7 (by decide) c3_7 h3_7 σ hsym h0 hz hd4
  · exact solve_v0_inv0 3 8 (by decide) c3_8 h3_8 σ hsym h0 hz hd4
  · exact solve_v0_inv0 3 9 (by decide) c3_9 h3_9 σ hsym h0 hz hd4
  · exact solve_v0_inv0 3 10 (by decide) c3_10 h3_10 σ hsym h0 hz hd4
  · exact solve_v0_inv0 3 11 (by decide) c3_11 h3_11 σ hsym h0 hz hd4
  · exact solve_v0_inv0 3 12 (by decide) c3_12 h3_12 σ hsym h0 hz hd4
  · exact solve_v0_inv0 3 13 (by decide) c3_13 h3_13 σ hsym h0 hz hd4
  · exact solve_v0_inv0 3 14 (by decide) c3_14 h3_14 σ hsym h0 hz hd4
  · exact solve_v0_inv0 3 15 (by decide) c3_15 h3_15 σ hsym h0 hz hd4
  · exact solve_v0_inv0 3 16 (by decide) c3_16 h3_16 σ hsym h0 hz hd4

private lemma solve_a4 (σ : Equiv.Perm (Fin 20)) (hsym : CentralSym 20 σ)
    (h0 : (σ 0).val = 4) (hd4 : 4 ≤ (σ⁻¹ 0).val ∧ (σ⁻¹ 0).val ≤ 15) : HasGoodSwap 20 σ := by
  have hcases : (σ⁻¹ 0).val = 4 ∨ (σ⁻¹ 0).val = 5 ∨ (σ⁻¹ 0).val = 6 ∨ (σ⁻¹ 0).val = 7 ∨ (σ⁻¹ 0).val = 8 ∨ (σ⁻¹ 0).val = 9 ∨ (σ⁻¹ 0).val = 10 ∨ (σ⁻¹ 0).val = 11 ∨ (σ⁻¹ 0).val = 12 ∨ (σ⁻¹ 0).val = 13 ∨ (σ⁻¹ 0).val = 14 ∨ (σ⁻¹ 0).val = 15 := by omega
  rcases hcases with hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz
  · exact solve_v0_inv0 4 4 (by decide) c4_4 h4_4 σ hsym h0 hz hd4
  · exact solve_v0_inv0 4 5 (by decide) c4_5 h4_5 σ hsym h0 hz hd4
  · exact solve_v0_inv0 4 6 (by decide) c4_6 h4_6 σ hsym h0 hz hd4
  · exact solve_v0_inv0 4 7 (by decide) c4_7 h4_7 σ hsym h0 hz hd4
  · exact solve_v0_inv0 4 8 (by decide) c4_8 h4_8 σ hsym h0 hz hd4
  · exact solve_v0_inv0 4 9 (by decide) c4_9 h4_9 σ hsym h0 hz hd4
  · exact solve_v0_inv0 4 10 (by decide) c4_10 h4_10 σ hsym h0 hz hd4
  · exact solve_v0_inv0 4 11 (by decide) c4_11 h4_11 σ hsym h0 hz hd4
  · exact solve_v0_inv0 4 12 (by decide) c4_12 h4_12 σ hsym h0 hz hd4
  · exact solve_v0_inv0 4 13 (by decide) c4_13 h4_13 σ hsym h0 hz hd4
  · exact solve_v0_inv0 4 14 (by decide) c4_14 h4_14 σ hsym h0 hz hd4
  · exact solve_v0_inv0 4 15 (by decide) c4_15 h4_15 σ hsym h0 hz hd4

private lemma solve_a5 (σ : Equiv.Perm (Fin 20)) (hsym : CentralSym 20 σ)
    (h0 : (σ 0).val = 5) (hd4 : 5 ≤ (σ⁻¹ 0).val ∧ (σ⁻¹ 0).val ≤ 14) : HasGoodSwap 20 σ := by
  have hcases : (σ⁻¹ 0).val = 5 ∨ (σ⁻¹ 0).val = 6 ∨ (σ⁻¹ 0).val = 7 ∨ (σ⁻¹ 0).val = 8 ∨ (σ⁻¹ 0).val = 9 ∨ (σ⁻¹ 0).val = 10 ∨ (σ⁻¹ 0).val = 11 ∨ (σ⁻¹ 0).val = 12 ∨ (σ⁻¹ 0).val = 13 ∨ (σ⁻¹ 0).val = 14 := by omega
  rcases hcases with hz | hz | hz | hz | hz | hz | hz | hz | hz | hz
  · exact solve_v0_inv0 5 5 (by decide) c5_5 h5_5 σ hsym h0 hz hd4
  · exact solve_v0_inv0 5 6 (by decide) c5_6 h5_6 σ hsym h0 hz hd4
  · exact solve_v0_inv0 5 7 (by decide) c5_7 h5_7 σ hsym h0 hz hd4
  · exact solve_v0_inv0 5 8 (by decide) c5_8 h5_8 σ hsym h0 hz hd4
  · exact solve_v0_inv0 5 9 (by decide) c5_9 h5_9 σ hsym h0 hz hd4
  · exact solve_v0_inv0 5 10 (by decide) c5_10 h5_10 σ hsym h0 hz hd4
  · exact solve_v0_inv0 5 11 (by decide) c5_11 h5_11 σ hsym h0 hz hd4
  · exact solve_v0_inv0 5 12 (by decide) c5_12 h5_12 σ hsym h0 hz hd4
  · exact solve_v0_inv0 5 13 (by decide) c5_13 h5_13 σ hsym h0 hz hd4
  · exact solve_v0_inv0 5 14 (by decide) c5_14 h5_14 σ hsym h0 hz hd4

private lemma solve_a6 (σ : Equiv.Perm (Fin 20)) (hsym : CentralSym 20 σ)
    (h0 : (σ 0).val = 6) (hd4 : 6 ≤ (σ⁻¹ 0).val ∧ (σ⁻¹ 0).val ≤ 13) : HasGoodSwap 20 σ := by
  have hcases : (σ⁻¹ 0).val = 6 ∨ (σ⁻¹ 0).val = 7 ∨ (σ⁻¹ 0).val = 8 ∨ (σ⁻¹ 0).val = 9 ∨ (σ⁻¹ 0).val = 10 ∨ (σ⁻¹ 0).val = 11 ∨ (σ⁻¹ 0).val = 12 ∨ (σ⁻¹ 0).val = 13 := by omega
  rcases hcases with hz | hz | hz | hz | hz | hz | hz | hz
  · exact solve_v0_inv0 6 6 (by decide) c6_6 h6_6 σ hsym h0 hz hd4
  · exact solve_v0_inv0 6 7 (by decide) c6_7 h6_7 σ hsym h0 hz hd4
  · exact solve_v0_inv0 6 8 (by decide) c6_8 h6_8 σ hsym h0 hz hd4
  · exact solve_v0_inv0 6 9 (by decide) c6_9 h6_9 σ hsym h0 hz hd4
  · exact solve_v0_inv0 6 10 (by decide) c6_10 h6_10 σ hsym h0 hz hd4
  · exact solve_v0_inv0 6 11 (by decide) c6_11 h6_11 σ hsym h0 hz hd4
  · exact solve_v0_inv0 6 12 (by decide) c6_12 h6_12 σ hsym h0 hz hd4
  · exact solve_v0_inv0 6 13 (by decide) c6_13 h6_13 σ hsym h0 hz hd4

private lemma solve_a7 (σ : Equiv.Perm (Fin 20)) (hsym : CentralSym 20 σ)
    (h0 : (σ 0).val = 7) (hd4 : 7 ≤ (σ⁻¹ 0).val ∧ (σ⁻¹ 0).val ≤ 12) : HasGoodSwap 20 σ := by
  have hcases : (σ⁻¹ 0).val = 7 ∨ (σ⁻¹ 0).val = 8 ∨ (σ⁻¹ 0).val = 9 ∨ (σ⁻¹ 0).val = 10 ∨ (σ⁻¹ 0).val = 11 ∨ (σ⁻¹ 0).val = 12 := by omega
  rcases hcases with hz | hz | hz | hz | hz | hz
  · exact solve_v0_inv0 7 7 (by decide) c7_7 h7_7 σ hsym h0 hz hd4
  · exact solve_v0_inv0 7 8 (by decide) c7_8 h7_8 σ hsym h0 hz hd4
  · exact solve_v0_inv0 7 9 (by decide) c7_9 h7_9 σ hsym h0 hz hd4
  · exact solve_v0_inv0 7 10 (by decide) c7_10 h7_10 σ hsym h0 hz hd4
  · exact solve_v0_inv0 7 11 (by decide) c7_11 h7_11 σ hsym h0 hz hd4
  · exact solve_v0_inv0 7 12 (by decide) c7_12 h7_12 σ hsym h0 hz hd4

private lemma solve_a8 (σ : Equiv.Perm (Fin 20)) (hsym : CentralSym 20 σ)
    (h0 : (σ 0).val = 8) (hd4 : 8 ≤ (σ⁻¹ 0).val ∧ (σ⁻¹ 0).val ≤ 11) : HasGoodSwap 20 σ := by
  have hcases : (σ⁻¹ 0).val = 8 ∨ (σ⁻¹ 0).val = 9 ∨ (σ⁻¹ 0).val = 10 ∨ (σ⁻¹ 0).val = 11 := by omega
  rcases hcases with hz | hz | hz | hz
  · exact solve_v0_inv0 8 8 (by decide) c8_8 h8_8 σ hsym h0 hz hd4
  · exact solve_v0_inv0 8 9 (by decide) c8_9 h8_9 σ hsym h0 hz hd4
  · exact solve_v0_inv0 8 10 (by decide) c8_10 h8_10 σ hsym h0 hz hd4
  · exact solve_v0_inv0 8 11 (by decide) c8_11 h8_11 σ hsym h0 hz hd4

private lemma solve_a9 (σ : Equiv.Perm (Fin 20)) (hsym : CentralSym 20 σ)
    (h0 : (σ 0).val = 9) (hd4 : 9 ≤ (σ⁻¹ 0).val ∧ (σ⁻¹ 0).val ≤ 10) : HasGoodSwap 20 σ := by
  have hcases : (σ⁻¹ 0).val = 9 ∨ (σ⁻¹ 0).val = 10 := by omega
  rcases hcases with hz | hz
  · exact solve_v0_inv0 9 9 (by decide) c9_9 h9_9 σ hsym h0 hz hd4
  · exact solve_v0_inv0 9 10 (by decide) c9_10 h9_10 σ hsym h0 hz hd4

private lemma solve_20 (σ : Equiv.Perm (Fin 20))
    (hsym : Fin.revPerm * σ * Fin.revPerm = σ) : HasGoodSwap 20 σ := by
  apply wlog_d4 (by omega) ⟨10, rfl⟩ σ hsym
  intro τ ht hlt hd1 hd2
  change (τ 0).val < 10 at hlt
  change (τ 0).val ≤ (τ⁻¹ 0).val at hd1
  change (τ⁻¹ 0).val ≤ 19 - (τ 0).val at hd2
  have hcases : (τ 0).val = 0 ∨ (τ 0).val = 1 ∨ (τ 0).val = 2 ∨ (τ 0).val = 3 ∨ (τ 0).val = 4 ∨ (τ 0).val = 5 ∨ (τ 0).val = 6 ∨ (τ 0).val = 7 ∨ (τ 0).val = 8 ∨ (τ 0).val = 9 := by omega
  rcases hcases with h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0
  · exact solve_v0 20 0 ⟨10,rfl⟩ (by omega) c0_0 h0_0 τ ht h0 ⟨by omega, by omega⟩
  · exact solve_a1 τ ht h0 ⟨by omega, by omega⟩
  · exact solve_a2 τ ht h0 ⟨by omega, by omega⟩
  · exact solve_a3 τ ht h0 ⟨by omega, by omega⟩
  · exact solve_a4 τ ht h0 ⟨by omega, by omega⟩
  · exact solve_a5 τ ht h0 ⟨by omega, by omega⟩
  · exact solve_a6 τ ht h0 ⟨by omega, by omega⟩
  · exact solve_a7 τ ht h0 ⟨by omega, by omega⟩
  · exact solve_a8 τ ht h0 ⟨by omega, by omega⟩
  · exact solve_a9 τ ht h0 ⟨by omega, by omega⟩

end Swap20

theorem OMA.solution : OMA.R_oeis_a320574_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H4 := by
  intro n heven h20 h21 σ hsym
  obtain ⟨m, rfl⟩ := heven
  have hm : m = 10 := by omega
  subst m
  exact Swap20.solve_20 σ hsym
