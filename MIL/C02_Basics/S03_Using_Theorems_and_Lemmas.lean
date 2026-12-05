-- BOTH:
module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import MIL.Common

variable (a b c d e : ℝ)
open Real

/- TEXT:
.. _using_theorems_and_lemmas:

정리와 보조정리 사용하기
------------------------

.. index:: inequalities

다시 쓰기는 등식을 증명할 때 유용하지만, 다른 종류의 정리는 어떻게 증명할까요?
예를 들어 :math:`b \le c`\ 이면 :math:`a + e^b \le a + e^c`\ 가 성립한다는
부등식은 어떻게 증명할 수 있을까요?
앞에서 정리에 인수와 가정을 줄 수 있고, ``apply``\ 와 ``exact`` 전술로
증명 목표를 풀 수 있다는 것을 보았습니다. 이 절에서는 이 방법들을 활용합니다.

라이브러리의 정리 ``le_refl``\ 과 ``le_trans``\ 를 살펴봅시다.
TEXT. -/
-- QUOTE:
#check (le_refl : ∀ a : ℝ, a ≤ a)
#check (le_trans : a ≤ b → b ≤ c → a ≤ c)
-- QUOTE.

/- TEXT:
:numref:`implication_and_the_universal_quantifier` 절에서 더 자세히 설명하듯,
``le_trans``\ 의 명제에서 생략된 괄호는 오른쪽부터 묶입니다.
따라서 ``a ≤ b → (b ≤ c → a ≤ c)``\ 로 읽습니다.

라이브러리 작성자는 ``le_trans``\ 의 인수 ``a``, ``b``, ``c``\ 를 암시적 인수로
정해 두었습니다. 보통 호출에서는 이 인수들을 생략하고, Lean은 정리를 사용하는 문맥에서
인수들을 추론합니다. 필요할 때 인수를 직접 지정하는 방법은 뒤에서 살펴봅니다.
예를 들어 문맥에 가정 ``h : a ≤ b``\ 와 ``h' : b ≤ c``\ 가 있으면,
다음 명령은 모두 타입 검사에 통과합니다.
TEXT. -/
section
-- QUOTE:
variable (h : a ≤ b) (h' : b ≤ c)

#check (le_refl : ∀ a : Real, a ≤ a)
#check (le_refl a : a ≤ a)
#check (le_trans : a ≤ b → b ≤ c → a ≤ c)
#check (le_trans h : b ≤ c → a ≤ c)
#check (le_trans h h' : a ≤ c)
-- QUOTE.

end

/- TEXT:
.. index:: apply, tactics ; apply, exact, tactics ; exact

``apply`` 전술은 일반적인 명제나 함의의 증명을 받아 그 결론을 현재 증명 목표에
맞추려고 합니다. 증명해야 할 가정이 남으면 새 증명 목표가 됩니다.
주어진 증명의 타입이 목표로 삼은 명제와 일치하면 ``apply`` 대신 ``exact`` 전술을 쓸 수 있습니다.
표기가 달라도 Lean이 두 타입을 정의상 같다고 판단하는 경우(정의적 동등성)도 포함합니다.
따라서 다음 예시는 모두 올바른 증명입니다.
TEXT. -/
-- QUOTE:
example (x y z : ℝ) (h₀ : x ≤ y) (h₁ : y ≤ z) : x ≤ z := by
  apply le_trans
  · apply h₀
  · apply h₁

example (x y z : ℝ) (h₀ : x ≤ y) (h₁ : y ≤ z) : x ≤ z := by
  apply le_trans h₀
  apply h₁

example (x y z : ℝ) (h₀ : x ≤ y) (h₁ : y ≤ z) : x ≤ z :=
  le_trans h₀ h₁

example (x : ℝ) : x ≤ x := by
  apply le_refl

example (x : ℝ) : x ≤ x :=
  le_refl x
-- QUOTE.

/- TEXT:
첫 번째 예시에서 ``le_trans``\ 를 적용하면 증명 목표가 두 개 생깁니다.
각 목표의 증명이 시작되는 곳을 글머리표(점)로 표시했습니다.
글머리표는 필수는 아니지만, 한 번에 한 목표에만 집중하도록 도와줍니다.
글머리표로 시작하는 블록 안에서는 증명 목표 하나만 보이며,
그 블록이 끝나기 전에 해당 목표를 해결해야 합니다.
여기서는 다음 글머리표로 새 블록을 시작하여 첫 블록을 끝냈습니다.
들여쓰기를 줄여도 첫 블록을 끝낼 수 있습니다.
세 번째 예시와 마지막 예시에서는 전술 모드에 들어가지 않습니다.
``le_trans h₀ h₁``\ 과 ``le_refl x``\ 가 각각 필요한 증명항입니다.

다음은 라이브러리에서 더 살펴볼 만한 정리들입니다.
TEXT. -/
-- QUOTE:
#check (le_refl : ∀ a, a ≤ a)
#check (le_trans : a ≤ b → b ≤ c → a ≤ c)
#check (lt_of_le_of_lt : a ≤ b → b < c → a < c)
#check (lt_of_lt_of_le : a < b → b ≤ c → a < c)
#check (lt_trans : a < b → b < c → a < c)
-- QUOTE.

/- TEXT:
이 정리들을 ``apply`` 및 ``exact``\ 와 함께 사용해 다음을 증명해 봅시다.
TEXT. -/
-- 직접 증명해 봅시다.
-- QUOTE:
example (h₀ : a ≤ b) (h₁ : b < c) (h₂ : c ≤ d) (h₃ : d < e) : a < e := by
  sorry
-- QUOTE.

-- SOLUTIONS:
example (h₀ : a ≤ b) (h₁ : b < c) (h₂ : c ≤ d) (h₃ : d < e) : a < e := by
  apply lt_of_le_of_lt h₀
  apply lt_trans h₁
  exact lt_of_le_of_lt h₂ h₃

/- TEXT:
.. index:: linarith, tactics ; linarith

Lean에는 이런 증명을 자동으로 해 주는 전술도 있습니다.
TEXT. -/
-- QUOTE:
example (h₀ : a ≤ b) (h₁ : b < c) (h₂ : c ≤ d) (h₃ : d < e) : a < e := by
  linarith
-- QUOTE.

/- TEXT:
``linarith`` 전술은 *선형 산술*\ 을 다루도록 설계되었습니다.
TEXT. -/
section

-- QUOTE:
example (h : 2 * a ≤ 3 * b) (h' : 1 ≤ a) (h'' : d = 2) : d + a ≤ 5 * b := by
  linarith
-- QUOTE.

end

/- TEXT:
``linarith``\ 는 문맥에 있는 등식과 부등식에 더해, 인수로 넘긴 부등식도 사용합니다.
다음 예시의 ``exp_le_exp.mpr h'``\ 는 ``exp b ≤ exp c``\ 의 증명입니다.
그 이유는 잠시 뒤에 설명합니다.

Lean에서는 함수 ``f``\ 를 인수 ``x``\ 에 적용할 때 ``f x`` 라고 씁니다.
사실이나 정리 ``h``\ 를 인수 ``x``\ 에 적용할 때도 같은 방식으로 ``h x`` 라고 씁니다.
괄호는 ``f (x + y)`` 처럼 인수가 복합 표현식일 때만 필요합니다.
괄호 없이 쓴 ``f x + y``\ 는 ``(f x) + y``\ 로 해석됩니다.
TEXT. -/
-- QUOTE:
example (h : 1 ≤ a) (h' : b ≤ c) : 2 + a + exp b ≤ 3 * a + exp c := by
  linarith [exp_le_exp.mpr h']
-- QUOTE.

/- TEXT:
.. index:: exponential, logarithm

실수의 부등식을 증명할 때 쓸 수 있는 라이브러리 정리를 더 살펴봅시다.
TEXT. -/
-- QUOTE:
#check (exp_le_exp : exp a ≤ exp b ↔ a ≤ b)
#check (exp_lt_exp : exp a < exp b ↔ a < b)
#check (log_le_log : 0 < a → a ≤ b → log a ≤ log b)
#check (log_lt_log : 0 < a → a < b → log a < log b)
#check (add_le_add : a ≤ b → c ≤ d → a + c ≤ b + d)
#check (add_le_add_right : a ≤ b → ∀ c, c + a ≤ c + b)
#check (add_le_add_left : a ≤ b → ∀ c, a + c ≤ b + c)
#check (add_lt_add_of_le_of_lt : a ≤ b → c < d → a + c < b + d)
#check (add_lt_add_of_lt_of_le : a < b → c ≤ d → a + c < b + d)
#check (add_lt_add_right : a < b → ∀ c, c + a < c + b)
#check (add_lt_add_left : a < b → ∀ c, a + c < b + c)
#check (add_nonneg : 0 ≤ a → 0 ≤ b → 0 ≤ a + b)
#check (add_pos : 0 < a → 0 < b → 0 < a + b)
#check (add_pos_of_pos_of_nonneg : 0 < a → 0 ≤ b → 0 < a + b)
#check (exp_pos : ∀ a, 0 < exp a)
-- QUOTE.

/- TEXT:
``exp_le_exp`` 나 ``exp_lt_exp`` 같은 정리에는 “필요충분조건”을 나타내는
*동치* 기호가 들어 있습니다.
(VS Code에서는 ``\lr`` 또는 ``\iff``\ 로 입력할 수 있습니다.)
이 논리 연결사는 다음 장에서 더 자세히 설명합니다.
이런 정리를 ``rw``\ 와 함께 쓰면 현재 증명 목표를 동치인 목표로 바꿀 수 있습니다.
TEXT. -/
-- QUOTE:
example (h : a ≤ b) : exp a ≤ exp b := by
  rw [exp_le_exp]
  exact h
-- QUOTE.

/- TEXT:
이 절에서는 동치를 다른 방식으로 사용합니다.
``h : A ↔ B``\ 가 동치의 증명이라면 ``h.mp``\ 는 정방향 ``A → B``\ 의 증명이고,
``h.mpr``\ 는 역방향 ``B → A``\ 의 증명입니다.
``mp``\ 는 “modus ponens”, ``mpr``\ 는 “modus ponens reverse”의 약자입니다.
원한다면 ``h.mp``\ 와 ``h.mpr`` 대신 각각 ``h.1``\ 과 ``h.2``\ 를 써도 됩니다.
따라서 다음과 같이 증명할 수 있습니다.
TEXT. -/
-- QUOTE:
example (h₀ : a ≤ b) (h₁ : c < d) : a + exp c + e < b + exp d + e := by
  apply add_lt_add_of_lt_of_le
  · apply add_lt_add_of_le_of_lt h₀
    apply exp_lt_exp.mpr h₁
  apply le_refl
-- QUOTE.

/- TEXT:
첫 줄의 ``apply add_lt_add_of_lt_of_le``\ 는 증명 목표를 두 개 만듭니다.
여기서도 글머리표로 첫 번째 목표의 증명과 두 번째 목표의 증명을 구분합니다.

.. index:: norm_num, tactics ; norm_num

다음 예시들을 직접 풀어 봅시다.
가운데 예시는 ``norm_num`` 전술로 구체적인 수에 관한 목표를 해결할 수 있음을 보여 줍니다.
TEXT. -/
-- QUOTE:
example (h₀ : d ≤ e) : c + exp (a + d) ≤ c + exp (a + e) := by sorry

example : (0 : ℝ) < 1 := by norm_num

example (h : a ≤ b) : log (1 + exp a) ≤ log (1 + exp b) := by
  have h₀ : 0 < 1 + exp a := by sorry
  apply log_le_log h₀
  sorry
-- QUOTE.

-- SOLUTIONS:
example (h₀ : d ≤ e) : c + exp (a + d) ≤ c + exp (a + e) := by
  apply add_le_add_right
  rw [exp_le_exp]
  apply add_le_add_right h₀

-- `linarith`를 사용하는 다른 방법입니다.
example (h₀ : d ≤ e) : c + exp (a + d) ≤ c + exp (a + e) := by
  have : exp (a + d) ≤ exp (a + e) := by
    rw [exp_le_exp]
    linarith
  linarith [this]

example (h : a ≤ b) : log (1 + exp a) ≤ log (1 + exp b) := by
  have h₀ : 0 < 1 + exp a := by linarith [exp_pos a]
  apply log_le_log h₀
  apply add_le_add_right (exp_le_exp.mpr h)

/- TEXT:
지금까지 본 예시에서 알 수 있듯, 필요한 라이브러리 정리를 찾는 일은
형식화의 중요한 부분입니다. 다음 방법들을 활용할 수 있습니다.

* Mathlib의 `GitHub 저장소 <https://github.com/leanprover-community/mathlib4>`_\ 를 둘러봅니다.

* Mathlib `웹사이트 <https://leanprover-community.github.io/mathlib4_docs/>`_\ 의 API 문서를 이용합니다.

* `Loogle <https://loogle.lean-lang.org>`_\ 에서 패턴으로 Lean과 Mathlib의 정의 및 정리를 검색합니다.

* Mathlib의 이름 규칙과 편집기의 Ctrl-space 자동 완성을 활용하여 정리 이름을 추측합니다.
  Lean에서 이름이 ``A_of_B_of_C``\ 인 정리는 ``B``\ 와 ``C`` 꼴의 가정으로부터
  ``A`` 꼴의 결론을 이끌어 냅니다. 이때 ``A``, ``B``, ``C``\ 는 각 내용을
  소리 내어 읽었을 때의 표현을 대략 반영합니다.
  그래서 ``x + y ≤ ...`` 같은 부등식을 증명하는 정리 이름은 대개 ``add_le``\ 로 시작합니다.
  ``add_le``\ 를 입력하고 Ctrl-space를 누르면 후보를 볼 수 있습니다.
  Ctrl-space를 두 번 누르면 자동 완성 후보에 관한 정보가 더 많이 표시됩니다.

* VS Code에서 코드에 나오는 정리 이름을 마우스 오른쪽 버튼으로 클릭하면
  그 정리가 정의된 파일로 이동하는 메뉴가 나타납니다. 그 정리의 정의 근처에서 비슷한 정리를 찾을 수 있습니다.

* 라이브러리에서 현재 목표에 쓸 수 있는 정리를 찾으려면 ``apply?`` 전술을 사용합니다.
TEXT. -/
-- QUOTE:
example : 0 ≤ a ^ 2 := by
  -- apply?
  exact sq_nonneg a
-- QUOTE.

/- TEXT:
이 예시에서 ``apply?``\ 를 시험하려면 ``exact`` 명령이 있는 줄 전체를 지운 뒤, 바로 앞줄의 주석을 해제하세요.
이 방법들로 다음 예시에 필요한 정리도 찾아 봅시다.
TEXT. -/
-- QUOTE:
example (h : a ≤ b) : c - exp b ≤ c - exp a := by
  sorry
-- QUOTE.

-- SOLUTIONS:
example (h : a ≤ b) : c - exp b ≤ c - exp a := by
  apply sub_le_sub_left
  exact exp_le_exp.mpr h

-- 다른 방법:
example (h : a ≤ b) : c - exp b ≤ c - exp a := by
  linarith [exp_le_exp.mpr h]

/- TEXT:
같은 방법들을 써서 ``apply?`` 대신 ``linarith``\ 로도 증명을 마칠 수 있는지 확인해 봅시다.

부등식 예시를 하나 더 살펴봅시다.
TEXT. -/
-- QUOTE:
example : 2*a*b ≤ a^2 + b^2 := by
  have h : 0 ≤ a^2 - 2*a*b + b^2
  calc
    a^2 - 2*a*b + b^2 = (a - b)^2 := by ring
    _ ≥ 0 := by apply pow_two_nonneg

  calc
    2*a*b = 2*a*b + 0 := by ring
    _ ≤ 2*a*b + (a^2 - 2*a*b + b^2) := add_le_add (le_refl _) h
    _ = a^2 + b^2 := by ring
-- QUOTE.

/- TEXT:
Mathlib에서는 ``*`` 나 ``^`` 같은 이항 연산자 앞뒤에 보통 공백을 두지만,
이 예시에서는 공백을 줄이는 쪽이 더 읽기 쉽습니다. 몇 가지 살펴볼 점이 있습니다.

첫째, 표현식 ``s ≥ t``\ 와 ``t ≤ s`` 사이에는 정의적 동등성이 있습니다.
원칙적으로는 두 표현을 서로 바꿔 쓸 수 있습니다.
다만 Lean의 일부 자동화는 이 둘이 같다는 것을 알아보지 못하므로,
Mathlib에서는 대체로 ``≥`` 보다 ``≤``\ 를 선호합니다.

둘째, 여기서는 ``ring`` 전술을 여러 번 썼습니다. 증명에 드는 수고를 크게 줄여 줍니다.

마지막으로 두 번째 ``calc`` 증명의 둘째 줄에서는
``by exact add_le_add (le_refl _) h`` 대신
증명항 ``add_le_add (le_refl _) h``\ 를 바로 쓸 수 있다는 점을 눈여겨보세요.

사실 위 증명에서 아이디어가 필요한 부분은 가정 ``h``\ 를 찾아내는 일뿐입니다.
이 가정을 얻고 나면 두 번째 계산에는 선형 산술만 남으므로 ``linarith``\ 로 처리할 수 있습니다.
TEXT. -/
-- QUOTE:
example : 2*a*b ≤ a^2 + b^2 := by
  have h : 0 ≤ a^2 - 2*a*b + b^2
  calc
    a^2 - 2*a*b + b^2 = (a - b)^2 := by ring
    _ ≥ 0 := by apply pow_two_nonneg
  linarith
-- QUOTE.

/- TEXT:
한결 간결해졌습니다. 이번에는 이 아이디어로 다음 정리를 증명해 봅시다.
정리 ``abs_le'.mpr``\ 를 쓸 수 있습니다.
또한 논리곱을 두 증명 목표로 나누려면 ``constructor`` 전술이 필요합니다.
:numref:`conjunction_and_biimplication` 절을 참고하세요.
TEXT. -/
-- QUOTE:
example : |a*b| ≤ (a^2 + b^2)/2 := by
  sorry

#check abs_le'.mpr
-- QUOTE.

-- SOLUTIONS:
theorem fact1 : a*b*2 ≤ a^2 + b^2 := by
  have h : 0 ≤ a^2 - 2*a*b + b^2
  calc
    a^2 - 2*a*b + b^2 = (a - b)^2 := by ring
    _ ≥ 0 := by apply pow_two_nonneg
  linarith

theorem fact2 : -(a*b)*2 ≤ a^2 + b^2 := by
  have h : 0 ≤ a^2 + 2*a*b + b^2
  calc
    a^2 + 2*a*b + b^2 = (a + b)^2 := by ring
    _ ≥ 0 := by apply pow_two_nonneg
  linarith

example : |a*b| ≤ (a^2 + b^2)/2 := by
  have h : (0 : ℝ) < 2 := by norm_num
  apply abs_le'.mpr
  constructor
  · rw [le_div_iff₀ h]
    apply fact1
  rw [le_div_iff₀ h]
  apply fact2

/- TEXT:
이 문제를 풀어냈다면 축하합니다!
수학을 형식화하는 실력이 한 단계 더 늘었습니다.
TEXT. -/
