-- BOTH:
module
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Basic.Real.Basic
public import MIL.Common

/- TEXT:
.. _proving_identities_in_algebraic_structures:

대수 구조에서 항등식 증명하기
--------------------------------

.. index:: ring (algebraic structure)

수학에서 *환(ring)*\ 은 원소들의 모임 :math:`R`\ 에
덧셈 :math:`+`\ 와 곱셈 :math:`\times`, 상수 :math:`0`\ 과 :math:`1`,
그리고 각 원소 :math:`x`\ 를 :math:`-x`\ 로 보내는 연산을 갖춘 구조입니다.
이 구조는 다음 조건을 만족합니다.

* :math:`R`\ 은 덧셈 :math:`+`\ 에 대해 *가환군(abelian group)*\ 을 이룹니다.
  덧셈의 항등원은 :math:`0`\ 이고, 각 원소 :math:`x`\ 의 덧셈 역원은 :math:`-x`\ 입니다.
* 곱셈에는 결합법칙이 성립하고, 곱셈의 항등원은 :math:`1`\ 입니다.
  덧셈에 대한 곱셈의 분배법칙은 양쪽에서 성립합니다.

Lean에서는 이 원소들의 모임을 *타입* ``R``\ 로 나타냅니다.
환의 공리를 Lean으로 쓰면 다음과 같습니다.
TEXT. -/
section
-- QUOTE:
variable (R : Type*) [Ring R]

#check (add_assoc : ∀ a b c : R, a + b + c = a + (b + c))
#check (add_comm : ∀ a b : R, a + b = b + a)
#check (zero_add : ∀ a : R, 0 + a = a)
#check (neg_add_cancel : ∀ a : R, -a + a = 0)
#check (mul_assoc : ∀ a b c : R, a * b * c = a * (b * c))
#check (mul_one : ∀ a : R, a * 1 = a)
#check (one_mul : ∀ a : R, 1 * a = a)
#check (mul_add : ∀ a b c : R, a * (b + c) = a * b + a * c)
#check (add_mul : ∀ a b c : R, (a + b) * c = a * c + b * c)
-- QUOTE.

end

/- TEXT:

첫 줄의 대괄호는 나중에 자세히 설명합니다.
지금은 타입 ``R``\ 과 그 위의 환 구조를 선언한다고 이해하면 됩니다.
이후에는 ``R``\ 의 원소로 환의 연산을 쓰고, 라이브러리에 있는 환에 관한 정리를 사용할 수 있습니다.

익숙한 정리 이름도 보일 것입니다. 앞 절에서 실수 계산에 썼던 정리들입니다.
Lean에서는 자연수나 정수처럼 구체적인 수학적 구조뿐 아니라,
환처럼 공리로 성질을 정한 추상적인 구조에 대해서도 증명할 수 있습니다.
또한 추상적인 구조와 구체적인 구조 모두에서 *공통된 성질을 바탕으로 추론*\ 할 수 있으며,
필요한 인스턴스를 Lean이 알아보도록 설정할 수도 있습니다.
따라서 환에 관한 정리는 정수 ``ℤ``, 유리수 ``ℚ``, 복소수 ``ℂ``\ 와 같은 구체적인 환에 적용할 수 있습니다.
순서환이나 체처럼 환의 성질을 모두 갖춘 구조에도 적용할 수 있습니다.

.. index:: commutative ring

하지만 실수의 중요한 성질이 모든 환에서 성립하는 것은 아닙니다.
예를 들어 실수의 곱셈에는 교환법칙이 성립하지만, 일반적인 환에서는 그렇지 않습니다.
선형대수를 배웠다면 :math:`n \times n` 실수 행렬을 떠올려 보세요.
이 행렬들은 환을 이루지만, 곱셈에는 보통 교환법칙이 성립하지 않습니다.
``R``\ 을 *가환환(commutative ring)*\ 으로 선언하면,
앞 절의 모든 정리에서 ``ℝ``\ 를 ``R``\ 로 바꾸어도 그대로 성립합니다.
TEXT. -/
section
-- QUOTE:
variable (R : Type*) [CommRing R]
variable (a b c d : R)

example : c * b * a = b * (a * c) := by ring

example : (a + b) * (a + b) = a * a + 2 * (a * b) + b * b := by ring

example : (a + b) * (a - b) = a ^ 2 - b ^ 2 := by ring

example (hyp : c = d * a + b) (hyp' : b = a * d) : c = 2 * a * d := by
  rw [hyp, hyp']
  ring
-- QUOTE.

end

/- TEXT:

나머지 증명도 고치지 않고 그대로 쓸 수 있는지 직접 확인해 보세요.
``by ring``, ``by linarith``, ``by sorry``\ 처럼 짧은 증명은
``by``\ 와 전술을 같은 줄에 써도 됩니다. 실제로도 이렇게 많이 씁니다.
증명 코드를 작성할 때는 간결함과 가독성 사이의 균형을 잡는 것이 좋습니다.

이번 절에서는 앞 절에서 익힌 방법을 연습하면서, 위에 나열한 환의 공리로 다른 성질들을 증명합니다.
대부분 Mathlib에 이미 있는 정리이지만 직접 증명해 볼 것입니다.
이름도 Mathlib과 똑같이 붙여, 라이브러리에 어떤 정리가 있고 이름을 어떻게 짓는지 익혀 봅시다.

.. index:: namespace, open, command ; open

Lean에도 프로그래밍 언어처럼 이름을 관리하는 기능이 있습니다.
*네임스페이스(namespace)* ``bar`` 안에서 정의나 정리 ``foo``\ 를 선언하면 전체 이름은 ``bar.foo``\ 가 됩니다.
이후 ``open bar``\ 로 네임스페이스를 *열면*, ``foo``\ 라는 짧은 이름으로 사용할 수 있습니다.
다음 예제에서는 기존 정리와 이름이 겹쳐 오류가 나지 않도록,
직접 증명하는 정리를 새 네임스페이스 ``MyRing`` 안에 둡니다.

``add_zero``\ 와 ``add_neg_cancel``\ 을 환의 공리에 따로 넣을 필요는 없습니다.
다음 예제처럼 다른 공리로 증명할 수 있기 때문입니다.
TEXT. -/
-- QUOTE:
namespace MyRing
variable {R : Type*} [Ring R]

theorem add_zero (a : R) : a + 0 = a := by rw [add_comm, zero_add]

theorem add_neg_cancel (a : R) : a + -a = 0 := by rw [add_comm, neg_add_cancel]

#check MyRing.add_zero
#check add_zero

end MyRing
-- QUOTE.

/- TEXT:

이렇게 하면 라이브러리의 정리를 직접 증명해 본 뒤에도 기존 라이브러리의 정리를 계속 쓸 수 있습니다.
치팅은 하지 마세요!
이어지는 연습문제에서는 이 절에서 앞서 증명한 환의 성질만 사용해야 합니다.

(``(R : Type*)``\ 의 소괄호를 ``{R : Type*}``\ 처럼 중괄호로 바꾼 것도 눈치채셨나요?
이렇게 쓰면 ``R``\ 을 *암시적 인수(implicit argument)*\ 로 선언합니다.
곧 설명할 내용이니 지금은 넘어가도 괜찮습니다.)

다음 정리는 여러 증명에서 유용하게 쓸 수 있습니다.
TEXT. -/
-- BOTH:
namespace MyRing
variable {R : Type*} [Ring R]

-- EXAMPLES:
-- QUOTE:
theorem neg_add_cancel_left (a b : R) : -a + (a + b) = b := by
  rw [← add_assoc, neg_add_cancel, zero_add]
-- QUOTE.

/- TEXT:

같은 성질을 다른 쪽에서 적용하는 다음 정리도 증명해 보세요.
TEXT. -/
-- Prove these:
-- QUOTE:
theorem add_neg_cancel_right (a b : R) : a + b + -b = a := by
  sorry
-- QUOTE.

-- SOLUTIONS:
theorem add_neg_cancel_rightαα (a b : R) : a + b + -b = a := by
  rw [add_assoc, add_neg_cancel, add_zero]

/- TEXT:

이 정리들을 이용해 다음을 증명해 보세요.
TEXT. -/
-- QUOTE:
theorem add_left_cancel {a b c : R} (h : a + b = a + c) : b = c := by
  sorry

theorem add_right_cancel {a b c : R} (h : a + b = c + b) : a = c := by
  sorry
-- QUOTE.

-- SOLUTIONS:
theorem add_left_cancelαα {a b c : R} (h : a + b = a + c) : b = c := by
  rw [← neg_add_cancel_left a b, h, neg_add_cancel_left]

theorem add_right_cancelαα {a b c : R} (h : a + b = c + b) : a = c := by
  rw [← add_neg_cancel_right a b, h, add_neg_cancel_right]

/- TEXT:

순서를 잘 잡으면 등식으로 세 번만 변형해서 각 정리를 증명할 수 있습니다.

.. index:: implicit argument

이제 중괄호의 역할을 살펴봅시다.
문맥에 ``a``, ``b``, ``c``\ 와 가정 ``h : a + b = a + c``\ 가 주어졌고,
목표는 ``b = c``\ 를 증명하는 것이라고 합시다.
Lean에서는 수학적 대상뿐 아니라 가정이나 이미 증명한 사실도 정리의 인수로 넘길 수 있습니다.
따라서 ``add_left_cancel a b c h``\ 를 쓰면 ``b = c``\ 가 증명되리라고 생각할 수 있습니다.
하지만 ``h``\ 만 보아도 ``a``, ``b``, ``c``\ 가 무엇인지 알 수 있으므로, 이를 따로 적을 필요는 없습니다.
지금처럼 몇 글자 더 쓰는 정도는 괜찮지만,
복잡한 표현식을 다룰 때마다 모든 인수를 쓰기는 번거롭습니다.
이런 인수를 *암시적*\ 으로 선언하면 직접 적지 않아도 됩니다.
Lean이 뒤에 오는 인수나 가정 등에서 필요한 정보를 추론합니다.
``{a b c : R}``\ 의 중괄호가 바로 이런 뜻입니다.
따라서 위 정리는 ``add_left_cancel h``\ 만으로 적용할 수 있습니다.

이를 활용해 환의 공리로 ``a * 0 = 0``\ 을 증명해 봅시다.
TEXT. -/
-- QUOTE:
theorem mul_zero (a : R) : a * 0 = 0 := by
  have h : a * 0 + a * 0 = a * 0 + 0 := by
    rw [← mul_add, add_zero, add_zero]
  rw [add_left_cancel h]
-- QUOTE.

/- TEXT:
.. index:: have, tactics ; have

여기서는 새로운 전술 ``have``\ 를 사용했습니다. 증명을 한 줄씩 따라가 봅시다.
``have`` 전술은 원래 목표와 같은 문맥에서 ``a * 0 + a * 0 = a * 0 + 0``\ 이라는 새 목표를 만듭니다.
들여쓴 전술 블록은 이 새 목표를 증명하는 부분입니다.
이렇게 들여쓰기를 이용하면 중간 증명을 따로 작성할 수 있습니다.
블록을 마치면 원래 목표로 돌아옵니다.
이때 방금 증명한 사실이 가정 ``h``\ 로 추가되므로, 이후 증명에서 사용할 수 있습니다.
이제 남은 목표는 ``add_left_cancel h``\ 가 증명하는 내용과 정확히 일치합니다.

.. index:: apply, tactics ; apply, exact, tactics ; exact

마지막 줄을 ``apply add_left_cancel h``\ 나 ``exact add_left_cancel h``\ 로 써도 증명을 마칠 수 있습니다.
``exact`` 전술은 현재 목표를 완전히 증명하는 증명항을 받아, 새 목표를 만들지 않고 증명을 마칩니다.
``apply``\ 에는 아직 일부가 빠진 증명을 넘길 수도 있습니다.
빠진 부분은 Lean이 자동으로 추론하거나 새로운 증명 목표로 남깁니다.
``apply``\ 로도 ``exact``\ 의 역할을 대신할 수 있습니다.
그래도 ``exact``\ 를 쓰면 코드를 읽기 쉽고, 라이브러리가 바뀌었을 때 유지보수하기도 수월합니다.

곱셈의 교환법칙은 가정하지 않았다는 점을 기억하세요.
따라서 다음 정리도 따로 증명해야 합니다.
TEXT. -/
-- QUOTE:
theorem zero_mul (a : R) : 0 * a = 0 := by
  sorry
-- QUOTE.

-- SOLUTIONS:
theorem zero_mulαα (a : R) : 0 * a = 0 := by
  have h : 0 * a + 0 * a = 0 * a + 0 := by rw [← add_mul, add_zero, add_zero]
  rw [add_left_cancel h]

/- TEXT:

지금까지 배운 내용으로 다음 연습문제의 ``sorry``\ 도 채워 보세요.
이 절에서 증명한 환의 성질과,
`a = b`\ 이면 `b = a`\ 라는 보조정리 ``Eq.symm``\ 만 사용해 보세요.
TEXT. -/
-- QUOTE:
theorem neg_eq_of_add_eq_zero {a b : R} (h : a + b = 0) : -a = b := by
  sorry

theorem eq_neg_of_add_eq_zero {a b : R} (h : a + b = 0) : a = -b := by
  sorry

theorem neg_zero : (-0 : R) = 0 := by
  apply neg_eq_of_add_eq_zero
  rw [add_zero]

theorem neg_neg (a : R) : - -a = a := by
  sorry
-- QUOTE.

-- SOLUTIONS:
theorem neg_eq_of_add_eq_zeroαα {a b : R} (h : a + b = 0) : -a = b := by
  rw [← neg_add_cancel_left a b, h, add_zero]

theorem eq_neg_of_add_eq_zeroαα {a b : R} (h : a + b = 0) : a = -b := by
  apply Eq.symm
  apply neg_eq_of_add_eq_zero
  rw [add_comm, h]

theorem neg_zeroαα : (-0 : R) = 0 := by
  apply neg_eq_of_add_eq_zero
  rw [add_zero]

theorem neg_negαα (a : R) : - -a = a := by
  apply neg_eq_of_add_eq_zero
  rw [neg_add_cancel]

-- BOTH:
end MyRing

/- TEXT:

셋째 정리에서는 ``0`` 대신 ``(-0 : R)``\ 로 타입을 함께 적었습니다.
``R``\ 을 명시하지 않으면 Lean이 여기서 쓰려는 ``0``\ 의 타입을 알 수 없어,
기본적으로 자연수로 해석하기 때문입니다.

Lean에서는 환의 뺄셈이 덧셈 역원을 더하는 것과 같음을 증명할 수 있습니다.
TEXT. -/
-- Examples.
section
variable {R : Type*} [Ring R]

-- QUOTE:
example (a b : R) : a - b = a + -b :=
  sub_eq_add_neg a b
-- QUOTE.

end

/- TEXT:

실수의 뺄셈은 처음부터 이렇게 *정의*\ 되어 있습니다.
TEXT. -/
-- QUOTE:
example (a b : ℝ) : a - b = a + -b :=
  rfl

example (a b : ℝ) : a - b = a + -b := by
  rfl
-- QUOTE.

/- TEXT:
.. index:: rfl, reflexivity, tactics ; refl and reflexivity, definitional equality

증명항 ``rfl``\ 은 "reflexivity(반사성)"의 줄임말입니다.
``a - b = a + -b``\ 의 증명으로 ``rfl``\ 을 쓰면,
Lean은 정의를 펼쳐 양쪽이 같음을 확인합니다. ``rfl`` 전술도 같은 일을 합니다.
이처럼 정의를 펼쳐 두 식이 같음을 확인할 수 있는 경우는
Lean의 논리에서 말하는 *정의적 동등성(definitional equality)*\ 의 한 예입니다.
즉, ``sub_eq_add_neg``\ 로 ``a - b``\ 를 ``a + -b``\ 로 바꿀 수도 있고,
실수를 다루는 일부 문맥에서는 이런 다시 쓰기 없이 두 식을 서로 바꾸어 쓸 수도 있습니다.
이제 앞 절의 정리 ``self_sub``\ 를 증명할 준비가 되었습니다.
TEXT. -/
-- BOTH:
namespace MyRing
variable {R : Type*} [Ring R]

-- EXAMPLES:
-- QUOTE:
theorem self_sub (a : R) : a - a = 0 := by
  sorry
-- QUOTE.

-- SOLUTIONS:
theorem self_subαα (a : R) : a - a = 0 := by
  rw [sub_eq_add_neg, add_neg_cancel]

/- TEXT:

먼저 ``rw``\ 를 사용해 이 정리를 증명해 보세요.
이번에는 환 ``R``\ 을 실수로 바꾸고, ``apply``\ 나 ``exact``\ 로도 증명해 보세요.

Lean은 모든 환에서 ``1 + 1 = 2``\ 가 성립한다는 것을 알고 있습니다.
이를 이용해 앞 절의 정리 ``two_mul``\ 도 증명해 보세요.
TEXT. -/
-- QUOTE:
-- BOTH:
theorem one_add_one_eq_two : 1 + 1 = (2 : R) := by
  norm_num

-- EXAMPLES:
theorem two_mul (a : R) : 2 * a = a + a := by
  sorry
-- QUOTE.

-- SOLUTIONS:
theorem two_mulαα (a : R) : 2 * a = a + a := by
  rw [← one_add_one_eq_two, add_mul, one_mul]

-- BOTH:
end MyRing

/- TEXT:
.. index:: group (algebraic structure)

앞서 증명한 덧셈과 덧셈 역원의 성질 중에는 환의 공리 일부만으로도 성립하는 것이 있습니다.
덧셈의 교환법칙조차 필요하지 않은 경우도 있습니다.
환보다 조건이 적은 *군(group)*\ 의 공리는 다음과 같습니다.
TEXT. -/
section
-- QUOTE:
variable (A : Type*) [AddGroup A]

#check (add_assoc : ∀ a b c : A, a + b + c = a + (b + c))
#check (zero_add : ∀ a : A, 0 + a = a)
#check (neg_add_cancel : ∀ a : A, -a + a = 0)
-- QUOTE.

end

/- TEXT:

보통 군의 연산에 교환법칙이 성립하면 덧셈 표기를 쓰고, 그렇지 않으면 곱셈 표기를 씁니다.
Lean도 덧셈 표기와 곱셈 표기를 쓰는 군을 모두 제공합니다.
각 표기에 맞는 가환군은 ``AddCommGroup``\ 과 ``CommGroup``\ 입니다.
TEXT. -/
-- BOTH:
section
-- QUOTE:
variable {G : Type*} [Group G]

-- EXAMPLES:
#check (mul_assoc : ∀ a b c : G, a * b * c = a * (b * c))
#check (one_mul : ∀ a : G, 1 * a = a)
#check (inv_mul_cancel : ∀ a : G, a⁻¹ * a = 1)
-- QUOTE.

/- TEXT:

자신감이 붙었다면, 이 공리만으로 다음 군의 성질들을 증명해 보세요.
증명 도중 필요한 보조정리도 직접 만들어야 합니다.
막히면 이 절에서 살펴본 증명을 참고하세요.
TEXT. -/
-- BOTH:
namespace MyGroup

-- EXAMPLES:
-- QUOTE:
theorem mul_inv_cancel (a : G) : a * a⁻¹ = 1 := by
  sorry

theorem mul_one (a : G) : a * 1 = a := by
  sorry

theorem mul_inv_rev (a b : G) : (a * b)⁻¹ = b⁻¹ * a⁻¹ := by
  sorry
-- QUOTE.

-- SOLUTIONS:
theorem mul_inv_cancelαα (a : G) : a * a⁻¹ = 1 := by
  have h : (a * a⁻¹)⁻¹ * (a * a⁻¹ * (a * a⁻¹)) = 1 := by
    rw [mul_assoc, ← mul_assoc a⁻¹ a, inv_mul_cancel, one_mul, inv_mul_cancel]
  rw [← h, ← mul_assoc, inv_mul_cancel, one_mul]

theorem mul_oneαα (a : G) : a * 1 = a := by
  rw [← inv_mul_cancel a, ← mul_assoc, mul_inv_cancel, one_mul]

theorem mul_inv_revαα (a b : G) : (a * b)⁻¹ = b⁻¹ * a⁻¹ := by
  rw [← one_mul (b⁻¹ * a⁻¹), ← inv_mul_cancel (a * b), mul_assoc, mul_assoc, ← mul_assoc b b⁻¹,
    mul_inv_cancel, one_mul, mul_inv_cancel, mul_one]

-- BOTH:
end MyGroup

end

/- TEXT:
.. index:: group (tactic), tactics ; group, tactics ; noncomm_ring, tactics ; abel

이런 보조정리를 매번 하나씩 적용하기는 번거롭습니다.
Mathlib에는 이런 계산을 대부분 자동으로 처리할 수 있도록 ``ring``\ 과 비슷한 전술이 마련되어 있습니다.
``group``\ 은 비가환 곱셈군에, ``abel``\ 은 가환 덧셈군에, ``noncomm_ring``\ 은 비가환환에 사용합니다.
대수 구조는 ``Ring``\ 과 ``CommRing``\ 이라고 하면서 전술은 ``noncomm_ring``\ 과 ``ring``\ 이라고 부르는 점이
의아할 수도 있습니다.
여기에는 역사적인 배경도 있지만, 더 자주 쓰는 가환환 전술에 짧은 이름을 붙여 편하게 쓰려는 뜻도 있습니다.
TEXT. -/
