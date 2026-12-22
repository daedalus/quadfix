"""Compatibility facade: the implementation lives in the concern modules.

This module re-exports the whole public API so ``import quadfix.acl`` keeps
working after the split.
"""

from __future__ import annotations

from .adapters import *  # noqa: F401, F403
from .air import *  # noqa: F401, F403
from .air import _make_parser  # noqa: F401
from .analysis import *  # noqa: F401, F403
from .analysis import _REPLACEMENTS, _rewritten_source  # noqa: F401
from .cache import *  # noqa: F401, F403
from .cegis import *  # noqa: F401, F403
from .cli import *  # noqa: F401, F403
from .common import *  # noqa: F401, F403
from .config import *  # noqa: F401, F403
from .demo import *  # noqa: F401, F403
from .fragments import *  # noqa: F401, F403
from .growth import *  # noqa: F401, F403
from .library import *  # noqa: F401, F403
from .mechanical import *  # noqa: F401, F403
from .mechanisms import *  # noqa: F401, F403
from .oracle import *  # noqa: F401, F403
from .paths import *  # noqa: F401, F403
from .proof import *  # noqa: F401, F403
from .proof import (  # noqa: F401
    _PATH,
    _Alarm,
    _behaviours_differ,
    _differ,
    _lift,
    _observe,
    _PathContext,
    _show_behaviour,
    _unsupported,
)
from .sarif import *  # noqa: F401, F403
from .signatures import *  # noqa: F401, F403
from .similarity import *  # noqa: F401, F403
from .specs import *  # noqa: F401, F403
from .targets import *  # noqa: F401, F403
from .tensor import *  # noqa: F401, F403
from .views import *  # noqa: F401, F403
