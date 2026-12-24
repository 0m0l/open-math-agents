import OMAReductions.R_oeis_a054860_R1_H2_R1_H2_R1
import Mathlib

/-
  Every m with 4396 < m ≤ 4546 satisfies the leftover claim of oeis-a054860.R1.H2.R1.H2.R1, by explicit witnesses.
  The witnesses come from the same search used for the parent split (4246 < m ≤ 4396).
  The leftover is every m > 4546.
-/

namespace OMA.R_oeis_a054860_R1_H2_R1_H2_R1_H2_R1

private theorem exists_4397 (he : Even 4397) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4397 :=
  absurd he (by decide)
private theorem exists_4398 (he : Even 4398) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4398 :=
  ⟨7, 4391, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4399 (he : Even 4399) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4399 :=
  absurd he (by decide)
private theorem exists_4400 (he : Even 4400) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4400 :=
  ⟨3, 4397, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4401 (he : Even 4401) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4401 :=
  absurd he (by decide)
private theorem exists_4402 (he : Even 4402) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4402 :=
  ⟨5, 4397, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4403 (he : Even 4403) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4403 :=
  absurd he (by decide)
private theorem exists_4404 (he : Even 4404) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4404 :=
  ⟨7, 4397, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4405 (he : Even 4405) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4405 :=
  absurd he (by decide)
private theorem exists_4406 (he : Even 4406) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4406 :=
  ⟨43, 4363, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4407 (he : Even 4407) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4407 :=
  absurd he (by decide)
private theorem exists_4408 (he : Even 4408) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4408 :=
  ⟨11, 4397, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4409 (he : Even 4409) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4409 :=
  absurd he (by decide)
private theorem exists_4410 (he : Even 4410) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4410 :=
  ⟨13, 4397, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4411 (he : Even 4411) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4411 :=
  absurd he (by decide)
private theorem exists_4412 (he : Even 4412) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4412 :=
  ⟨3, 4409, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4413 (he : Even 4413) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4413 :=
  absurd he (by decide)
private theorem exists_4414 (he : Even 4414) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4414 :=
  ⟨5, 4409, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4415 (he : Even 4415) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4415 :=
  absurd he (by decide)
private theorem exists_4416 (he : Even 4416) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4416 :=
  ⟨7, 4409, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4417 (he : Even 4417) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4417 :=
  absurd he (by decide)
private theorem exists_4418 (he : Even 4418) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4418 :=
  ⟨61, 4357, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4419 (he : Even 4419) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4419 :=
  absurd he (by decide)
private theorem exists_4420 (he : Even 4420) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4420 :=
  ⟨11, 4409, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4421 (he : Even 4421) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4421 :=
  absurd he (by decide)
private theorem exists_4422 (he : Even 4422) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4422 :=
  ⟨13, 4409, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4423 (he : Even 4423) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4423 :=
  absurd he (by decide)
private theorem exists_4424 (he : Even 4424) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4424 :=
  ⟨3, 4421, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4425 (he : Even 4425) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4425 :=
  absurd he (by decide)
private theorem exists_4426 (he : Even 4426) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4426 :=
  ⟨3, 4423, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4427 (he : Even 4427) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4427 :=
  absurd he (by decide)
private theorem exists_4428 (he : Even 4428) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4428 :=
  ⟨5, 4423, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4429 (he : Even 4429) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4429 :=
  absurd he (by decide)
private theorem exists_4430 (he : Even 4430) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4430 :=
  ⟨7, 4423, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4431 (he : Even 4431) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4431 :=
  absurd he (by decide)
private theorem exists_4432 (he : Even 4432) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4432 :=
  ⟨11, 4421, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4433 (he : Even 4433) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4433 :=
  absurd he (by decide)
private theorem exists_4434 (he : Even 4434) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4434 :=
  ⟨11, 4423, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4435 (he : Even 4435) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4435 :=
  absurd he (by decide)
private theorem exists_4436 (he : Even 4436) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4436 :=
  ⟨13, 4423, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4437 (he : Even 4437) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4437 :=
  absurd he (by decide)
private theorem exists_4438 (he : Even 4438) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4438 :=
  ⟨17, 4421, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4439 (he : Even 4439) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4439 :=
  absurd he (by decide)
private theorem exists_4440 (he : Even 4440) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4440 :=
  ⟨17, 4423, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4441 (he : Even 4441) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4441 :=
  absurd he (by decide)
private theorem exists_4442 (he : Even 4442) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4442 :=
  ⟨19, 4423, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4443 (he : Even 4443) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4443 :=
  absurd he (by decide)
private theorem exists_4444 (he : Even 4444) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4444 :=
  ⟨3, 4441, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4445 (he : Even 4445) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4445 :=
  absurd he (by decide)
private theorem exists_4446 (he : Even 4446) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4446 :=
  ⟨5, 4441, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4447 (he : Even 4447) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4447 :=
  absurd he (by decide)
private theorem exists_4448 (he : Even 4448) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4448 :=
  ⟨7, 4441, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4449 (he : Even 4449) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4449 :=
  absurd he (by decide)
private theorem exists_4450 (he : Even 4450) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4450 :=
  ⟨3, 4447, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4451 (he : Even 4451) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4451 :=
  absurd he (by decide)
private theorem exists_4452 (he : Even 4452) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4452 :=
  ⟨5, 4447, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4453 (he : Even 4453) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4453 :=
  absurd he (by decide)
private theorem exists_4454 (he : Even 4454) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4454 :=
  ⟨3, 4451, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4455 (he : Even 4455) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4455 :=
  absurd he (by decide)
private theorem exists_4456 (he : Even 4456) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4456 :=
  ⟨5, 4451, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4457 (he : Even 4457) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4457 :=
  absurd he (by decide)
private theorem exists_4458 (he : Even 4458) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4458 :=
  ⟨7, 4451, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4459 (he : Even 4459) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4459 :=
  absurd he (by decide)
private theorem exists_4460 (he : Even 4460) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4460 :=
  ⟨3, 4457, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4461 (he : Even 4461) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4461 :=
  absurd he (by decide)
private theorem exists_4462 (he : Even 4462) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4462 :=
  ⟨5, 4457, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4463 (he : Even 4463) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4463 :=
  absurd he (by decide)
private theorem exists_4464 (he : Even 4464) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4464 :=
  ⟨7, 4457, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4465 (he : Even 4465) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4465 :=
  absurd he (by decide)
private theorem exists_4466 (he : Even 4466) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4466 :=
  ⟨3, 4463, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4467 (he : Even 4467) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4467 :=
  absurd he (by decide)
private theorem exists_4468 (he : Even 4468) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4468 :=
  ⟨5, 4463, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4469 (he : Even 4469) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4469 :=
  absurd he (by decide)
private theorem exists_4470 (he : Even 4470) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4470 :=
  ⟨7, 4463, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4471 (he : Even 4471) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4471 :=
  absurd he (by decide)
private theorem exists_4472 (he : Even 4472) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4472 :=
  ⟨31, 4441, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4473 (he : Even 4473) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4473 :=
  absurd he (by decide)
private theorem exists_4474 (he : Even 4474) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4474 :=
  ⟨11, 4463, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4475 (he : Even 4475) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4475 :=
  absurd he (by decide)
private theorem exists_4476 (he : Even 4476) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4476 :=
  ⟨13, 4463, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4477 (he : Even 4477) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4477 :=
  absurd he (by decide)
private theorem exists_4478 (he : Even 4478) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4478 :=
  ⟨31, 4447, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4479 (he : Even 4479) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4479 :=
  absurd he (by decide)
private theorem exists_4480 (he : Even 4480) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4480 :=
  ⟨17, 4463, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4481 (he : Even 4481) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4481 :=
  absurd he (by decide)
private theorem exists_4482 (he : Even 4482) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4482 :=
  ⟨19, 4463, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4483 (he : Even 4483) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4483 :=
  absurd he (by decide)
private theorem exists_4484 (he : Even 4484) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4484 :=
  ⟨3, 4481, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4485 (he : Even 4485) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4485 :=
  absurd he (by decide)
private theorem exists_4486 (he : Even 4486) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4486 :=
  ⟨3, 4483, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4487 (he : Even 4487) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4487 :=
  absurd he (by decide)
private theorem exists_4488 (he : Even 4488) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4488 :=
  ⟨5, 4483, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4489 (he : Even 4489) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4489 :=
  absurd he (by decide)
private theorem exists_4490 (he : Even 4490) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4490 :=
  ⟨7, 4483, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4491 (he : Even 4491) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4491 :=
  absurd he (by decide)
private theorem exists_4492 (he : Even 4492) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4492 :=
  ⟨11, 4481, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4493 (he : Even 4493) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4493 :=
  absurd he (by decide)
private theorem exists_4494 (he : Even 4494) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4494 :=
  ⟨11, 4483, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4495 (he : Even 4495) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4495 :=
  absurd he (by decide)
private theorem exists_4496 (he : Even 4496) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4496 :=
  ⟨3, 4493, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4497 (he : Even 4497) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4497 :=
  absurd he (by decide)
private theorem exists_4498 (he : Even 4498) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4498 :=
  ⟨5, 4493, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4499 (he : Even 4499) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4499 :=
  absurd he (by decide)
private theorem exists_4500 (he : Even 4500) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4500 :=
  ⟨7, 4493, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4501 (he : Even 4501) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4501 :=
  absurd he (by decide)
private theorem exists_4502 (he : Even 4502) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4502 :=
  ⟨19, 4483, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4503 (he : Even 4503) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4503 :=
  absurd he (by decide)
private theorem exists_4504 (he : Even 4504) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4504 :=
  ⟨11, 4493, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4505 (he : Even 4505) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4505 :=
  absurd he (by decide)
private theorem exists_4506 (he : Even 4506) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4506 :=
  ⟨13, 4493, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4507 (he : Even 4507) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4507 :=
  absurd he (by decide)
private theorem exists_4508 (he : Even 4508) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4508 :=
  ⟨61, 4447, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4509 (he : Even 4509) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4509 :=
  absurd he (by decide)
private theorem exists_4510 (he : Even 4510) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4510 :=
  ⟨3, 4507, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4511 (he : Even 4511) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4511 :=
  absurd he (by decide)
private theorem exists_4512 (he : Even 4512) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4512 :=
  ⟨5, 4507, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4513 (he : Even 4513) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4513 :=
  absurd he (by decide)
private theorem exists_4514 (he : Even 4514) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4514 :=
  ⟨7, 4507, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4515 (he : Even 4515) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4515 :=
  absurd he (by decide)
private theorem exists_4516 (he : Even 4516) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4516 :=
  ⟨3, 4513, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4517 (he : Even 4517) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4517 :=
  absurd he (by decide)
private theorem exists_4518 (he : Even 4518) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4518 :=
  ⟨5, 4513, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4519 (he : Even 4519) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4519 :=
  absurd he (by decide)
private theorem exists_4520 (he : Even 4520) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4520 :=
  ⟨3, 4517, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4521 (he : Even 4521) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4521 :=
  absurd he (by decide)
private theorem exists_4522 (he : Even 4522) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4522 :=
  ⟨3, 4519, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4523 (he : Even 4523) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4523 :=
  absurd he (by decide)
private theorem exists_4524 (he : Even 4524) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4524 :=
  ⟨5, 4519, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4525 (he : Even 4525) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4525 :=
  absurd he (by decide)
private theorem exists_4526 (he : Even 4526) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4526 :=
  ⟨3, 4523, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4527 (he : Even 4527) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4527 :=
  absurd he (by decide)
private theorem exists_4528 (he : Even 4528) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4528 :=
  ⟨5, 4523, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4529 (he : Even 4529) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4529 :=
  absurd he (by decide)
private theorem exists_4530 (he : Even 4530) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4530 :=
  ⟨7, 4523, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4531 (he : Even 4531) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4531 :=
  absurd he (by decide)
private theorem exists_4532 (he : Even 4532) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4532 :=
  ⟨13, 4519, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4533 (he : Even 4533) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4533 :=
  absurd he (by decide)
private theorem exists_4534 (he : Even 4534) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4534 :=
  ⟨11, 4523, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4535 (he : Even 4535) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4535 :=
  absurd he (by decide)
private theorem exists_4536 (he : Even 4536) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4536 :=
  ⟨13, 4523, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4537 (he : Even 4537) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4537 :=
  absurd he (by decide)
private theorem exists_4538 (he : Even 4538) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4538 :=
  ⟨19, 4519, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4539 (he : Even 4539) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4539 :=
  absurd he (by decide)
private theorem exists_4540 (he : Even 4540) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4540 :=
  ⟨17, 4523, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4541 (he : Even 4541) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4541 :=
  absurd he (by decide)
private theorem exists_4542 (he : Even 4542) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4542 :=
  ⟨19, 4523, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4543 (he : Even 4543) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4543 :=
  absurd he (by decide)
private theorem exists_4544 (he : Even 4544) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4544 :=
  ⟨31, 4513, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4545 (he : Even 4545) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4545 :=
  absurd he (by decide)
private theorem exists_4546 (he : Even 4546) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4546 :=
  ⟨23, 4523, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_4397_4416 (m : ℕ) (hlo : 4397 ≤ m) (hhi : m ≤ 4416) (he : Even m) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = m := by
  interval_cases m
  · exact exists_4397 he
  · exact exists_4398 he
  · exact exists_4399 he
  · exact exists_4400 he
  · exact exists_4401 he
  · exact exists_4402 he
  · exact exists_4403 he
  · exact exists_4404 he
  · exact exists_4405 he
  · exact exists_4406 he
  · exact exists_4407 he
  · exact exists_4408 he
  · exact exists_4409 he
  · exact exists_4410 he
  · exact exists_4411 he
  · exact exists_4412 he
  · exact exists_4413 he
  · exact exists_4414 he
  · exact exists_4415 he
  · exact exists_4416 he
private theorem exists_block_4417_4436 (m : ℕ) (hlo : 4417 ≤ m) (hhi : m ≤ 4436) (he : Even m) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = m := by
  interval_cases m
  · exact exists_4417 he
  · exact exists_4418 he
  · exact exists_4419 he
  · exact exists_4420 he
  · exact exists_4421 he
  · exact exists_4422 he
  · exact exists_4423 he
  · exact exists_4424 he
  · exact exists_4425 he
  · exact exists_4426 he
  · exact exists_4427 he
  · exact exists_4428 he
  · exact exists_4429 he
  · exact exists_4430 he
  · exact exists_4431 he
  · exact exists_4432 he
  · exact exists_4433 he
  · exact exists_4434 he
  · exact exists_4435 he
  · exact exists_4436 he
private theorem exists_block_4437_4456 (m : ℕ) (hlo : 4437 ≤ m) (hhi : m ≤ 4456) (he : Even m) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = m := by
  interval_cases m
  · exact exists_4437 he
  · exact exists_4438 he
  · exact exists_4439 he
  · exact exists_4440 he
  · exact exists_4441 he
  · exact exists_4442 he
  · exact exists_4443 he
  · exact exists_4444 he
  · exact exists_4445 he
  · exact exists_4446 he
  · exact exists_4447 he
  · exact exists_4448 he
  · exact exists_4449 he
  · exact exists_4450 he
  · exact exists_4451 he
  · exact exists_4452 he
  · exact exists_4453 he
  · exact exists_4454 he
  · exact exists_4455 he
  · exact exists_4456 he
private theorem exists_block_4457_4476 (m : ℕ) (hlo : 4457 ≤ m) (hhi : m ≤ 4476) (he : Even m) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = m := by
  interval_cases m
  · exact exists_4457 he
  · exact exists_4458 he
  · exact exists_4459 he
  · exact exists_4460 he
  · exact exists_4461 he
  · exact exists_4462 he
  · exact exists_4463 he
  · exact exists_4464 he
  · exact exists_4465 he
  · exact exists_4466 he
  · exact exists_4467 he
  · exact exists_4468 he
  · exact exists_4469 he
  · exact exists_4470 he
  · exact exists_4471 he
  · exact exists_4472 he
  · exact exists_4473 he
  · exact exists_4474 he
  · exact exists_4475 he
  · exact exists_4476 he
private theorem exists_block_4477_4496 (m : ℕ) (hlo : 4477 ≤ m) (hhi : m ≤ 4496) (he : Even m) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = m := by
  interval_cases m
  · exact exists_4477 he
  · exact exists_4478 he
  · exact exists_4479 he
  · exact exists_4480 he
  · exact exists_4481 he
  · exact exists_4482 he
  · exact exists_4483 he
  · exact exists_4484 he
  · exact exists_4485 he
  · exact exists_4486 he
  · exact exists_4487 he
  · exact exists_4488 he
  · exact exists_4489 he
  · exact exists_4490 he
  · exact exists_4491 he
  · exact exists_4492 he
  · exact exists_4493 he
  · exact exists_4494 he
  · exact exists_4495 he
  · exact exists_4496 he
private theorem exists_block_4497_4516 (m : ℕ) (hlo : 4497 ≤ m) (hhi : m ≤ 4516) (he : Even m) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = m := by
  interval_cases m
  · exact exists_4497 he
  · exact exists_4498 he
  · exact exists_4499 he
  · exact exists_4500 he
  · exact exists_4501 he
  · exact exists_4502 he
  · exact exists_4503 he
  · exact exists_4504 he
  · exact exists_4505 he
  · exact exists_4506 he
  · exact exists_4507 he
  · exact exists_4508 he
  · exact exists_4509 he
  · exact exists_4510 he
  · exact exists_4511 he
  · exact exists_4512 he
  · exact exists_4513 he
  · exact exists_4514 he
  · exact exists_4515 he
  · exact exists_4516 he
private theorem exists_block_4517_4536 (m : ℕ) (hlo : 4517 ≤ m) (hhi : m ≤ 4536) (he : Even m) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = m := by
  interval_cases m
  · exact exists_4517 he
  · exact exists_4518 he
  · exact exists_4519 he
  · exact exists_4520 he
  · exact exists_4521 he
  · exact exists_4522 he
  · exact exists_4523 he
  · exact exists_4524 he
  · exact exists_4525 he
  · exact exists_4526 he
  · exact exists_4527 he
  · exact exists_4528 he
  · exact exists_4529 he
  · exact exists_4530 he
  · exact exists_4531 he
  · exact exists_4532 he
  · exact exists_4533 he
  · exact exists_4534 he
  · exact exists_4535 he
  · exact exists_4536 he
private theorem exists_block_4537_4546 (m : ℕ) (hlo : 4537 ≤ m) (hhi : m ≤ 4546) (he : Even m) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = m := by
  interval_cases m
  · exact exists_4537 he
  · exact exists_4538 he
  · exact exists_4539 he
  · exact exists_4540 he
  · exact exists_4541 he
  · exact exists_4542 he
  · exact exists_4543 he
  · exact exists_4544 he
  · exact exists_4545 he
  · exact exists_4546 he

private theorem exists_of_range (m : ℕ) (hn : 4396 < m) (hN : m ≤ 4546) (he : Even m) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = m := by
  rcases Nat.lt_or_ge m 4417 with h4417 | h4417
  · exact exists_block_4397_4416 m (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h4417) he
  rcases Nat.lt_or_ge m 4437 with h4437 | h4437
  · exact exists_block_4417_4436 m h4417 (Nat.lt_succ_iff.mp h4437) he
  rcases Nat.lt_or_ge m 4457 with h4457 | h4457
  · exact exists_block_4437_4456 m h4437 (Nat.lt_succ_iff.mp h4457) he
  rcases Nat.lt_or_ge m 4477 with h4477 | h4477
  · exact exists_block_4457_4476 m h4457 (Nat.lt_succ_iff.mp h4477) he
  rcases Nat.lt_or_ge m 4497 with h4497 | h4497
  · exact exists_block_4477_4496 m h4477 (Nat.lt_succ_iff.mp h4497) he
  rcases Nat.lt_or_ge m 4517 with h4517 | h4517
  · exact exists_block_4497_4516 m h4497 (Nat.lt_succ_iff.mp h4517) he
  rcases Nat.lt_or_ge m 4537 with h4537 | h4537
  · exact exists_block_4517_4536 m h4517 (Nat.lt_succ_iff.mp h4537) he
  exact exists_block_4537_4546 m h4537 hN he

def H1 : Prop :=
  ∀ m : ℕ, 4396 < m → m ≤ 4546 → Even m → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = m

def H2 : Prop :=
  ∀ m : ℕ, 4546 < m → m ≤ 4*10^18 → Even m → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = m

theorem H1_holds : H1 := by
  intro m hn hN he
  exact exists_of_range m hn hN he

theorem main : H1 → H2 → OMA.R_oeis_a054860_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 m hl hx0 he
  rcases Nat.lt_or_ge 4546 m with h | h
  · exact h2 m h hx0 he
  · exact h1 m hl h he

end OMA.R_oeis_a054860_R1_H2_R1_H2_R1_H2_R1
