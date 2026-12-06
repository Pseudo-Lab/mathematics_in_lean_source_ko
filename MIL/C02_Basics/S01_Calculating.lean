module
public import MIL.Common
public import Mathlib.Basic.Real.Basic
/- TEXT:
계산
----

우리는 보통 수학적 계산을 하면서
이를 증명이라고 생각하지는 않는다.
하지만 Lean이 요구하는 대로
계산의 각 단계를 정당화하면
계산의 좌변과 우변이 같음을 증명하게 된다.

.. index:: rewrite, rw, tactics ; rw and rewrite

Lean에서 정리를 진술하는 것은 곧
그 정리를 증명한다는 목표(goal)를 제시하는 것과 같다.
Lean은 목표 안에서 항등식의 좌변을 우변으로 바꾸는
재작성(rewriting) 전술 ``rw``\ 를 제공한다.
``a``, ``b``, ``c``\ 가 실수일 때
``mul_assoc a b c``\ 는 항등식 ``a * b * c = a * (b * c)``\ 이고,
``mul_comm a b``\ 는 항등식 ``a * b = b * a``\ 이다.
Lean의 자동화 기능을 이용하면
대개 이러한 사실을 일일이 명시할 필요가 없다.
다만 원리를 설명할 때는 직접 명시하는 편이 유용하다.
Lean에서 곱셈은 왼쪽으로 결합하므로
``mul_assoc``\ 의 좌변은 ``(a * b) * c``\ 로 쓸 수도 있다.
그러나 Lean의 표기 관례에 맞춰
Lean이 생략하는 괄호는 우리도 생략하는 편이 좋다.

``rw``\ 를 직접 써 보자.

.. index:: real numbers
TEXT. -/
-- 예제.
-- QUOTE:
example (a b c : ℝ) : a * b * c = b * (a * c) := by
  rw [mul_comm a b]
  rw [mul_assoc b a c]
-- QUOTE.

/- TEXT:
예제 파일 맨 앞의 ``module``\ 과 ``public import`` 줄은
Mathlib에서 실수 이론과 유용한 자동화 기능을 가져온다.
더 정확히 말하면 ``module`` 줄은 Lean이 Mathlib에서 public으로 표시된
정의와 정리만 가져오도록 한다. ``public`` 키워드는 이 파일을 import하는
다른 파일에서도 가져온 정의와 정리의 public 속성을 유지하도록 한다.
지금은 이런 세부 사항을 신경 쓰지 않아도 된다. 여기서는 "import" 명령으로
Mathlib의 어느 부분을 사용할지 지정한다는 것만 알아 두면 된다.
이 교재에서는 설명을 간결하게 하기 위해 이러한 정보를 대개 생략한다.

예제를 자유롭게 수정해 결과를 확인해 보자.
VS Code에서는 ``ℝ`` 문자를 ``\R``\ 이나 ``\real``\ 로
입력할 수 있다.
기호는 스페이스나 탭 키를 눌러야 나타난다.
Lean 파일에서 기호 위에 마우스를 올리면
VS Code에 해당 기호의 입력 방법이 표시된다.
사용할 수 있는 약어를 모두 보고 싶다면 Ctrl-Shift-P를 누른 뒤
abbreviations를 입력해 ``Lean 4: Show Unicode Input Abbreviations`` 명령을 실행하면 된다.
키보드에서 백슬래시를 누르기 불편하다면
``lean4.input.leader`` 설정에서
시작 문자를 변경할 수 있다.

.. index:: proof state, local context, goal

커서가 전술 증명 중간에 있으면
Lean은 *Lean Infoview* 창에
현재 *증명 상태(proof state)*\ 를 보여 준다.
커서를 증명의 각 단계 뒤로 옮기면
증명 상태가 바뀌는 것을 확인할 수 있다.
Lean의 증명 상태는 보통 다음과 같은 형태로 나타난다.

.. code-block::

    1 goal
    x y : ℕ,
    h₁ : Prime x,
    h₂ : ¬Even x,
    h₃ : y > x
    ⊢ y ≥ 4

``⊢``\ 로 시작하는 줄 위의 줄들이 *문맥(context)*\ 이다.
현재 다루는 대상과 가정이 여기에 들어 있다.
이 예에는 대상 ``x``\ 와 ``y``\ 가 있으며
둘 다 자연수이다.
또 ``h₁``, ``h₂``, ``h₃``\ 라는 이름이 붙은
가정 세 개가 있다.
Lean에서는 문맥의 각 항목에 식별자를 붙여 구분한다.
이런 아래 첨자 이름은 ``h\1``, ``h\2``, ``h\3``\ 로 입력할 수 있지만,
규칙에 맞는 식별자라면 무엇이든 쓸 수 있다.
대신 ``h1``, ``h2``, ``h3``\ 를 써도 되고,
``foo``, ``bar``, ``baz``\ 를 써도 된다.
마지막 줄은 *목표(goal)*,
즉 증명해야 할 사실을 나타낸다.
증명해야 할 사실을 *타깃(target)*\ 이라 하고,
문맥과 타깃을 합친 것을 *목표*\ 라고 부르는 사람도 있다.
실제 사용에서는 대개 어느 의미로 쓰였는지 분명하다.

다음 항등식을 증명해 보자.
각 예제에서 ``sorry``\ 를 전술 증명으로 바꾸면 된다.
``rw`` 전술에서는 왼쪽 화살표(``\l``)를 써서
항등식을 뒤집을 수 있다.
예를 들어 ``rw [← mul_assoc a b c]``\ 는
현재 목표에서 ``a * (b * c)``\ 를 ``a * b * c``\ 로 바꾼다.
여기서 왼쪽 화살표는 ``mul_assoc``\ 이 나타내는 항등식을 우변에서 좌변 방향으로 적용한다는 뜻이다.
목표의 좌변이나 우변을 가리키는 것은 아니다.
TEXT. -/
-- 직접 해 보자.
-- QUOTE:
example (a b c : ℝ) : c * b * a = b * (a * c) := by
  sorry

example (a b c : ℝ) : a * (b * c) = b * (a * c) := by
  sorry
-- QUOTE.

-- SOLUTIONS:
example (a b c : ℝ) : c * b * a = b * (a * c) := by
  rw [mul_comm c b]
  rw [mul_assoc b c a]
  rw [mul_comm c a]

example (a b c : ℝ) : a * (b * c) = b * (a * c) := by
  rw [← mul_assoc a b c]
  rw [mul_comm a b]
  rw [mul_assoc b a c]

/- TEXT:
``mul_assoc``\ 이나 ``mul_comm`` 같은 항등식은 인자 없이 쓸 수도 있다.
이 경우 재작성 전술은 목표 안에서
항등식의 좌변과 일치하는 식을 찾아
처음 발견한 패턴을 사용한다.
TEXT. -/
-- 예제.
-- QUOTE:
example (a b c : ℝ) : a * b * c = b * c * a := by
  rw [mul_assoc]
  rw [mul_comm]
-- QUOTE.

/- TEXT:
*일부* 정보만 줄 수도 있다.
예를 들어 ``mul_comm a``\ 는 ``a * ?`` 꼴의 모든 패턴에 일치하며
일치한 식을 ``? * a``\ 로 바꾼다.
다음 두 예제를 풀어 보자.
첫 번째는 인자 없이,
두 번째는 인자를 하나만 주어 풀어 보자.
TEXT. -/
/- 첫 번째는 인자를 전혀 주지 않고,
   두 번째는 인자를 하나만 주고 풀어 보자. -/
-- QUOTE:
example (a b c : ℝ) : a * (b * c) = b * (c * a) := by
  sorry

example (a b c : ℝ) : a * (b * c) = b * (a * c) := by
  sorry
-- QUOTE.

-- SOLUTIONS:
example (a b c : ℝ) : a * (b * c) = b * (c * a) := by
  rw [mul_comm]
  rw [mul_assoc]

example (a b c : ℝ) : a * (b * c) = b * (a * c) := by
  rw [← mul_assoc]
  rw [mul_comm a]
  rw [mul_assoc]

/- TEXT:
지역 문맥(local context)에 있는 사실을 이용해 ``rw``\ 를 쓸 수도 있다.
TEXT. -/
-- 지역 문맥에 있는 사실 사용하기.
-- QUOTE:
example (a b c d e f : ℝ) (h : a * b = c * d) (h' : e = f) : a * (b * e) = c * (d * f) := by
  rw [h']
  rw [← mul_assoc]
  rw [h]
  rw [mul_assoc]
-- QUOTE.

/- TEXT:
다음 문제들을 풀어 보자. 두 번째 문제에서는 정리 ``sub_self``\ 를 쓰면 된다.
TEXT. -/
-- QUOTE:
example (a b c d e f : ℝ) (h : b * c = e * f) : a * b * c * d = a * e * f * d := by
  sorry

example (a b c d : ℝ) (hyp : c = b * a - d) (hyp' : d = a * b) : c = 0 := by
  sorry
-- QUOTE.

-- SOLUTIONS:
example (a b c d e f : ℝ) (h : b * c = e * f) : a * b * c * d = a * e * f * d := by
  rw [mul_assoc a]
  rw [h]
  rw [← mul_assoc]

example (a b c d : ℝ) (hyp : c = b * a - d) (hyp' : d = a * b) : c = 0 := by
  rw [hyp]
  rw [hyp']
  rw [mul_comm]
  rw [sub_self]

/- TEXT:
대괄호 안에 필요한 항등식을 쉼표로 구분해 나열하면
명령 하나로 여러 번 재작성할 수 있다.
TEXT. -/
-- QUOTE:
example (a b c d e f : ℝ) (h : a * b = c * d) (h' : e = f) : a * (b * e) = c * (d * f) := by
  rw [h', ← mul_assoc, h, mul_assoc]
-- QUOTE.

/- TEXT:
재작성 목록에서도 쉼표 뒤에 커서를 두면
단계별 진행 상황을 확인할 수 있다.

변수를 예제나 정리 바깥에서
미리 한 번에 선언해 두는 방법도 있다. 그러면 Lean이 해당 변수를 자동으로 포함한다.
TEXT. -/
section

-- QUOTE:
variable (a b c d e f : ℝ)

example (h : a * b = c * d) (h' : e = f) : a * (b * e) = c * (d * f) := by
  rw [h', ← mul_assoc, h, mul_assoc]
-- QUOTE.

end

/- TEXT:
위 증명의 시작 부분에서 전술 상태를 살펴보면
Lean이 모든 변수를 포함했음을 확인할 수 있다.
선언을 ``section ... end`` 블록 안에 넣으면
선언의 범위를 제한할 수 있다.
마지막으로 서론에서 소개한, 식의 타입을 확인하는
명령을 다시 살펴보자.
TEXT. -/
-- QUOTE:
section
variable (a b c : ℝ)

#check a
#check a + b
#check (a : ℝ)
#check mul_comm a b
#check (mul_comm a b : a * b = b * a)
#check mul_assoc c a b
#check mul_comm a
#check mul_comm

end
-- QUOTE.

/- TEXT:
``#check`` 명령은 대상과 사실 모두에 쓸 수 있다.
``#check a`` 명령을 실행하면 Lean은 ``a``\ 의 타입이 ``ℝ``\ 라고 알려 준다.
``#check mul_comm a b`` 명령을 실행하면
``mul_comm a b``\ 가 ``a * b = b * a``\ 라는 사실의 증명이라고 알려 준다.
``#check (a : ℝ)`` 명령에서는 ``a``\ 의 타입이 ``ℝ``\ 이어야 한다고 명시한다.
이 조건을 만족하지 않으면 Lean이 오류를 낸다.
마지막 세 ``#check`` 명령의 출력은 뒤에서 설명한다.
우선 출력 내용을 살펴보고
직접 ``#check`` 명령을 실행해 보아도 좋다.

예제를 몇 개 더 풀어 보자. 정리 ``two_mul a``\ 는
``2 * a = a + a``\ 임을 나타낸다. 정리 ``add_mul``\ 과 ``mul_add``\ 는
덧셈에 대한 곱셈의 분배법칙을,
정리 ``add_assoc``\ 은 덧셈의 결합법칙을 나타낸다.
정확한 진술은 ``#check`` 명령으로 확인해 보자.

.. index:: calc, tactics ; calc
TEXT. -/
section
variable (a b : ℝ)

-- QUOTE:
example : (a + b) * (a + b) = a * a + 2 * (a * b) + b * b := by
  rw [mul_add, add_mul, add_mul]
  rw [← add_assoc, add_assoc (a * a)]
  rw [mul_comm b a, ← two_mul]
-- QUOTE.

/- TEXT:
편집기에서 한 단계씩 따라가면
증명의 진행 과정을 이해할 수 있지만
증명 자체만 읽어서는 이해하기 어렵다.
Lean에서는 ``calc`` 키워드를 사용해
이러한 증명을 더 체계적으로 작성할 수 있다.
TEXT. -/
-- QUOTE:
example : (a + b) * (a + b) = a * a + 2 * (a * b) + b * b :=
  calc
    (a + b) * (a + b) = a * a + b * a + (a * b + b * b) := by
      rw [mul_add, add_mul, add_mul]
    _ = a * a + (b * a + a * b) + b * b := by
      rw [← add_assoc, add_assoc (a * a)]
    _ = a * a + 2 * (a * b) + b * b := by
      rw [mul_comm b a, ← two_mul]
-- QUOTE.

/- TEXT:
증명이 ``by``\ 로 시작하지 *않는다*\ 는 점에 주목하자.
``calc``\ 로 시작하는 식은 *증명 항(proof term)*\ 이다.
``calc`` 식은 전술 증명 안에서도 쓸 수 있다.
이 경우 Lean은 계산으로 얻은 증명 항을 이용해
목표를 해결하라는 지시로 해석한다.
``calc`` 문법은 까다롭다. 밑줄과 각 단계를 정당화하는 부분은
위 예제의 형식에 맞추어 작성해야 한다.
Lean은 들여쓰기를 기준으로
전술 블록이나 ``calc`` 블록의 시작과 끝을 판단한다.
위 증명의 들여쓰기를 바꿔 보면서 어떻게 되는지 확인해 보자.

``calc`` 증명은 먼저 각 단계를 정당화할 자리에
``sorry`` 전술을 넣어 전체 틀을 잡는 방식으로 쓸 수 있다.
정당화를 ``sorry``\ 로 둔 상태에서 Lean이 나머지 식을 받아들이는지 확인한 뒤,
전술로 각 단계를 정당화한다.
TEXT. -/
-- QUOTE:
example : (a + b) * (a + b) = a * a + 2 * (a * b) + b * b :=
  calc
    (a + b) * (a + b) = a * a + b * a + (a * b + b * b) := by
      sorry
    _ = a * a + (b * a + a * b) + b * b := by
      sorry
    _ = a * a + 2 * (a * b) + b * b := by
      sorry
-- QUOTE.

end

/- TEXT:
다음 항등식을 ``rw`` 전술만 쓰는 증명과
더 체계적인 ``calc`` 증명, 두 가지 방법으로 증명해 보자.
BOTH: -/
-- 직접 해 보자. 두 번째 문제에서는 아래에 나열한 정리들을 사용한다.
section
variable (a b c d : ℝ)

-- EXAMPLES:
example : (a + b) * (c + d) = a * c + a * d + b * c + b * d := by
  sorry
-- EXAMPLES.

/- TEXT:
다음 연습문제는 조금 더 어렵다.
아래 정리를 사용할 수 있으며 모두 사용할 필요는 없다.
TEXT. -/
-- QUOTE:
example (a b : ℝ) : (a + b) * (a - b) = a ^ 2 - b ^ 2 := by
  sorry

#check pow_two a
#check mul_sub a b c
#check add_mul a b c
#check add_sub a b c
#check sub_sub a b c
#check sub_add a b c
#check add_zero a
#check sub_zero a
#check sub_self a
-- QUOTE.

-- SOLUTIONS:

example : (a + b) * (c + d) = a * c + a * d + b * c + b * d := by
  rw [add_mul, mul_add, mul_add, ← add_assoc]

example : (a + b) * (c + d) = a * c + a * d + b * c + b * d := by
  calc (a + b) * (c + d) = a*(c+d) + b*(c+d) := by rw [add_mul]
  _  = (a*c+a*d) + (b*c+b*d) := by rw [mul_add, mul_add]
  _ = a * c + a * d + b * c + b * d := by rw [← add_assoc]

example (a b : ℝ) : (a + b) * (a - b) = a ^ 2 - b ^ 2 := by
  rw [add_mul, mul_sub, mul_sub, add_sub, mul_comm b a,
      ← pow_two, ← pow_two, sub_add, sub_self, sub_zero]

end

/- TEXT:
.. index:: rw, tactics ; rw and rewrite

문맥에 있는 가정도 재작성할 수 있다.
예를 들어 ``rw [mul_comm a b] at hyp``\ 는
가정 ``hyp``\ 에 있는 ``a * b``\ 를 ``b * a``\ 로 바꾼다.
TEXT. -/
-- EXAMPLES:

section
-- QUOTE:
variable (a b c d : ℝ)

example (hyp : c = d * a + b) (hyp' : b = a * d) : c = 2 * a * d := by
  rw [hyp'] at hyp
  rw [mul_comm d a] at hyp
  rw [← two_mul (a * d)] at hyp
  rw [← mul_assoc 2 a d] at hyp
  exact hyp
-- QUOTE.

/- TEXT:
.. index:: exact, tactics ; exact

마지막 단계에서는 ``exact`` 전술로 ``hyp``\ 를 사용해 목표를 해결할 수 있다.
이 단계에서 ``hyp``\ 가 목표와 정확히 일치하기 때문이다.

.. index:: ring (tactic), tactics ; ring

이 절의 마지막으로, Mathlib이 제공하는
유용한 자동화 전술인 ``ring``\ 을 살펴보자.
``ring``\ 은 어떤 가환환에서든 지역 가정 없이
환 공리만으로 도출되는 항등식을 증명하도록 설계된 전술이다.
TEXT. -/
-- QUOTE:
example : c * b * a = b * (a * c) := by
  ring

example : (a + b) * (a + b) = a * a + 2 * (a * b) + b * b := by
  ring

example : (a + b) * (a - b) = a ^ 2 - b ^ 2 := by
  ring

example (hyp : c = d * a + b) (hyp' : b = a * d) : c = 2 * a * d := by
  rw [hyp, hyp']
  ring
-- QUOTE.

end

/- TEXT:
``Mathlib.Basic.Real.Basic``\ 을 public import하면
``ring`` 전술도 간접적으로 함께 가져오게 된다.
다음 절에서 보겠지만 ``ring``\ 은
실수가 아닌 다른 구조에서의 계산에도 쓸 수 있다.
``import Mathlib.Tactic`` 명령으로
명시적으로 가져올 수도 있다.
다른 일반적인 대수 구조에서 쓸 수 있는
비슷한 전술도 뒤에서 살펴본다.

``rw``\ 의 변형인 ``nth_rw``\ 를 쓰면 목표에서 재작성할 식이 여러 번 나타날 때
특정 위치의 식만 골라 바꿀 수 있다.
일치하는 위치에는 1부터 번호를 붙인다.
따라서 다음 예에서 ``nth_rw 2 [h]``\ 는 ``a + b``\ 가 두 번째로 나타나는 위치의 식을
``c``\ 로 바꾼다.
EXAMPLES: -/
-- QUOTE:
example (a b c : ℕ) (h : a + b = c) : (a + b) * (a + b) = a * c + b * c := by
  nth_rw 2 [h]
  rw [add_mul]
-- QUOTE.
