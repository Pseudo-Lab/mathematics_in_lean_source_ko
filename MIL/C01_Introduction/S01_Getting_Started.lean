module
/- TEXT:
.. _getting-started:

시작하기
--------

이 책의 목표는 대화형 증명 보조기인 Lean 4로 수학을 형식화하는 방법을 익히는 것입니다.
기초적인 수학 지식은 있다고 가정하지만, 많은 지식을 요구하지는 않습니다.
정수론부터 측도론과 해석학까지 여러 분야의 예제를 다루되,
익숙하지 않은 분야도 책을 따라가며 배울 수 있도록 각 분야의 기초에 초점을 맞춥니다.
형식 기법을 미리 배웠을 필요도 없습니다.
형식화는 컴퓨터 프로그램을 짜는 일과 비슷합니다.
프로그래밍 언어처럼 규칙이 분명하고 Lean이 이해할 수 있는 언어로
수학적 정의, 정리, 증명을 작성합니다.
그러면 Lean은 피드백과 정보를 제공하고, 작성한 표현식을 해석해
올바른 형식인지 확인하며, 최종적으로 증명이 올바른지 검증합니다.

Lean에 대해 더 알아보려면
`Lean 프로젝트 페이지 <https://lean-lang.org>`_\ 와
`Lean 커뮤니티 웹 페이지 <https://leanprover-community.github.io/>`_\ 를 참고하세요.
이 교재는 Lean의 방대하고 꾸준히 성장하는 라이브러리인 *Mathlib*\ 을 바탕으로 합니다.
아직 참여하지 않았다면
`Lean Zulip 채팅 그룹 <https://leanprover.zulipchat.com/>`_\ 에도 꼭 참여해 보세요.
Lean을 즐겨 쓰는 사람들이 활발하게 소통합니다.
질문하면 반갑게 답해 주고, 막힐 때면 응원도 해 줍니다.

이 책은 온라인에서 PDF나 HTML로 읽을 수 있습니다.
다만 VS Code에서 Lean을 실행하고 직접 실습하면서 읽도록 구성했습니다.
다음 순서로 시작하세요.

1. `설치 안내 <https://lean-lang.org/install/>`_\ 에 따라 Lean 4와 VS Code를 설치합니다.

2. VS Code 오른쪽 위의 전칭 기호(∀)를 클릭합니다.
   그다음 `Open Project`, `Download Project`, `Mathematics in Lean`\ 을
   차례로 선택해 저장소를 내려받습니다.

3. 이 책의 각 절에는 예제와 연습문제가 들어 있는 Lean 파일이 하나씩 있습니다.
   장별로 정리된 파일은 ``MIL`` 폴더에서 찾을 수 있습니다.
   이 폴더를 복사해 그 복사본에서 예제를 시험해 보고 연습문제를 풀기를 권합니다.
   그러면 원본은 그대로 둘 수 있고, 아래에서 설명하듯이
   저장소에 변경 사항이 생겼을 때 업데이트하기도 쉽습니다.
   복사본의 이름은 ``my_files`` 등 원하는 이름으로 정해도 됩니다.
   복사본에 새 Lean 파일을 만들어도 좋습니다.

이제 다음 순서로 VS Code의 옆 패널에서 교재를 열 수 있습니다.

1. ``ctrl-shift-P`` (macOS에서는 ``command-shift-P``)\ 를 누릅니다.

2. 나타나는 입력창에 ``Lean 4: Docs: Show Documentation Resources``\ 를 입력하고
   Enter 키를 누릅니다. 메뉴에서 해당 항목이 강조 표시되는 순간 Enter 키로 선택해도 됩니다.

3. 새로 열린 창에서 ``Mathematics in Lean``\ 을 클릭합니다.

.. admonition:: 번역자 주
   :class: note

   위 절차에서는 공식 영문 실습 프로젝트를 내려받고 영문 교재를 엽니다.
   한국어로 번역된 절은 `팀 교재 사이트 <https://pseudo-lab.github.io/mathematics_in_lean_source_ko/>`_\ 에서 읽을 수 있습니다.

`Codespaces <https://github.com/codespaces>`_\ 를 이용해
클라우드에서 Lean과 VS Code를 실행할 수도 있습니다.
실행 방법은 GitHub의 Mathematics in Lean
`프로젝트 페이지 <https://github.com/leanprover-community/mathematics_in_lean>`_\ 에 나와 있습니다.
이때도 앞에서 설명한 대로 `MIL` 폴더의 복사본에서 작업하기를 권합니다.

이 교재와 저장소는 계속 개발 중입니다.
``mathematics_in_lean`` 폴더에서 ``git pull``\ 을 실행한 다음
``lake exe cache get``\ 을 실행하면 저장소를 업데이트할 수 있습니다.
(이 방법은 ``MIL`` 폴더의 내용을 수정하지 않았다는 전제에서 쓸 수 있습니다.
앞에서 복사본을 만들라고 권한 이유입니다.)

설명과 안내, 힌트가 담긴 교재를 읽으면서 ``MIL`` 폴더의 연습문제를 풀어 보세요.
본문에는 다음과 같은 예제가 자주 나옵니다.
TEXT. -/
-- QUOTE:
#eval "Hello, World!"
-- QUOTE.

/- TEXT:
해당 절의 Lean 파일에서 같은 예제를 찾을 수 있습니다.
예제 줄을 클릭하면 VS Code의 ``Lean InfoView`` 창에 Lean의 피드백이 표시됩니다.
``#eval`` 명령 위에 마우스 포인터를 올리면
Lean이 이 명령에 내놓은 결과가 팝업에 표시됩니다.
파일을 직접 고쳐 보거나 새로운 예제를 만들어 보세요.

이 책에는 도전해 볼 만한 연습문제도 많이 있습니다. 서둘러 건너뛰지 마세요!
Lean에서는 수학을 읽기만 하는 데 그치지 않고 직접 수학을 *합니다*.
연습문제를 풀어 보는 일이 이 경험의 핵심입니다.
모든 문제를 풀 필요는 없습니다.
필요한 기술을 충분히 익혔다고 느껴지면 다음으로 넘어가도 좋습니다.
각 절에 대응하는 ``solutions`` 폴더의 풀이와 언제든지 자신의 풀이를 비교할 수 있습니다.
TEXT. -/
